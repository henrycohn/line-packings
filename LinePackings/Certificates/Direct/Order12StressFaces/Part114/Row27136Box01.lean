module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27136_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27136_1_start : Option (Grid 12) := box27136_1_startRows.map Grid.ofRows
private theorem box27136_1_start_eq : (some (angleStart row27136Pattern row27136Cuts (204157319045446, 204526754952379))) = box27136_1_start := by decide +kernel

private def box27136_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_start.bind (run row27136Orientation.signs 10 0x3210213032109276769221309276ba53a0439041))).map Grid.toRows)
private def box27136_1_gram0_run0 : Option (Grid 12) := box27136_1_gram0_run0Rows.map Grid.ofRows
private theorem box27136_1_gram0_run0_eq : (box27136_1_start.bind (run row27136Orientation.signs 10 0x3210213032109276769221309276ba53a0439041)) = box27136_1_gram0_run0 := by decide +kernel

private theorem box27136_1_gram0_run : box27136_1_start.bind (run row27136Orientation.signs 10 0x3210213032109276769221309276ba53a0439041) = box27136_1_gram0_run0 :=
  box27136_1_gram0_run0_eq

private def box27136_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram0_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box27136_1_gram0_left : Option (Grid 12) := box27136_1_gram0_leftRows.map Grid.ofRows
private theorem box27136_1_gram0_left_eq : splitChild? row27136Orientation.signs box27136_1_gram0_run0 0 0 4 7 (-109603744591010) false = box27136_1_gram0_left := by decide +kernel

private def box27136_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram0_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box27136_1_gram0_right : Option (Grid 12) := box27136_1_gram0_rightRows.map Grid.ofRows
private theorem box27136_1_gram0_right_eq : splitChild? row27136Orientation.signs box27136_1_gram0_run0 0 0 4 7 (-109603744591010) true = box27136_1_gram0_right := by decide +kernel

private def box27136_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram0_left.bind (run row27136Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box27136_1_gram1_run0 : Option (Grid 12) := box27136_1_gram1_run0Rows.map Grid.ofRows
private theorem box27136_1_gram1_run0_eq : (box27136_1_gram0_left.bind (run row27136Orientation.signs 1 0x97a4)) = box27136_1_gram1_run0 := by decide +kernel

private theorem box27136_1_gram1_run : box27136_1_gram0_left.bind (run row27136Orientation.signs 1 0x97a4) = box27136_1_gram1_run0 :=
  box27136_1_gram1_run0_eq

def box27136_1_gram1 : Tree 12 := .close 1 0x97a4
private theorem box27136_1_gram1_checked : box27136_1_gram1.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box27136_1_gram1_run (by decide +kernel)

private theorem box27136_1_gram2_run : box27136_1_gram0_right.bind (run row27136Orientation.signs 0 0x0) = box27136_1_gram0_right :=
  run_from_zero row27136Orientation.signs 0 box27136_1_gram0_right

private def box27136_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram0_right 0 0 3 7 (112005162850217) false).map Grid.toRows)
private def box27136_1_gram2_left : Option (Grid 12) := box27136_1_gram2_leftRows.map Grid.ofRows
private theorem box27136_1_gram2_left_eq : splitChild? row27136Orientation.signs box27136_1_gram0_right 0 0 3 7 (112005162850217) false = box27136_1_gram2_left := by decide +kernel

private def box27136_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram0_right 0 0 3 7 (112005162850217) true).map Grid.toRows)
private def box27136_1_gram2_right : Option (Grid 12) := box27136_1_gram2_rightRows.map Grid.ofRows
private theorem box27136_1_gram2_right_eq : splitChild? row27136Orientation.signs box27136_1_gram0_right 0 0 3 7 (112005162850217) true = box27136_1_gram2_right := by decide +kernel

private def box27136_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram2_left.bind (run row27136Orientation.signs 6 0xa57353a773a575a375bab7a3))).map Grid.toRows)
private def box27136_1_gram3_run0 : Option (Grid 12) := box27136_1_gram3_run0Rows.map Grid.ofRows
private theorem box27136_1_gram3_run0_eq : (box27136_1_gram2_left.bind (run row27136Orientation.signs 6 0xa57353a773a575a375bab7a3)) = box27136_1_gram3_run0 := by decide +kernel

private theorem box27136_1_gram3_run : box27136_1_gram2_left.bind (run row27136Orientation.signs 6 0xa57353a773a575a375bab7a3) = box27136_1_gram3_run0 :=
  box27136_1_gram3_run0_eq

def box27136_1_gram3 : Tree 12 := .close 6 0xa57353a773a575a375bab7a3
private theorem box27136_1_gram3_checked : box27136_1_gram3.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27136_1_gram3_run (by decide +kernel)

private theorem box27136_1_gram4_run : box27136_1_gram2_right.bind (run row27136Orientation.signs 0 0x0) = box27136_1_gram2_right :=
  run_from_zero row27136Orientation.signs 0 box27136_1_gram2_right

private def box27136_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram2_right 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27136_1_gram4_left : Option (Grid 12) := box27136_1_gram4_leftRows.map Grid.ofRows
private theorem box27136_1_gram4_left_eq : splitChild? row27136Orientation.signs box27136_1_gram2_right 0 0 4 7 (-62142239410325) false = box27136_1_gram4_left := by decide +kernel

private def box27136_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram2_right 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27136_1_gram4_right : Option (Grid 12) := box27136_1_gram4_rightRows.map Grid.ofRows
private theorem box27136_1_gram4_right_eq : splitChild? row27136Orientation.signs box27136_1_gram2_right 0 0 4 7 (-62142239410325) true = box27136_1_gram4_right := by decide +kernel

private def box27136_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram4_left.bind (run row27136Orientation.signs 9 0xa2b3a1b5b9a393bab198b296b9a37194a974))).map Grid.toRows)
private def box27136_1_gram5_run0 : Option (Grid 12) := box27136_1_gram5_run0Rows.map Grid.ofRows
private theorem box27136_1_gram5_run0_eq : (box27136_1_gram4_left.bind (run row27136Orientation.signs 9 0xa2b3a1b5b9a393bab198b296b9a37194a974)) = box27136_1_gram5_run0 := by decide +kernel

private theorem box27136_1_gram5_run : box27136_1_gram4_left.bind (run row27136Orientation.signs 9 0xa2b3a1b5b9a393bab198b296b9a37194a974) = box27136_1_gram5_run0 :=
  box27136_1_gram5_run0_eq

private def box27136_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram5_run0 0 0 3 7 (153284763115675) false).map Grid.toRows)
private def box27136_1_gram5_left : Option (Grid 12) := box27136_1_gram5_leftRows.map Grid.ofRows
private theorem box27136_1_gram5_left_eq : splitChild? row27136Orientation.signs box27136_1_gram5_run0 0 0 3 7 (153284763115675) false = box27136_1_gram5_left := by decide +kernel

private def box27136_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram5_run0 0 0 3 7 (153284763115675) true).map Grid.toRows)
private def box27136_1_gram5_right : Option (Grid 12) := box27136_1_gram5_rightRows.map Grid.ofRows
private theorem box27136_1_gram5_right_eq : splitChild? row27136Orientation.signs box27136_1_gram5_run0 0 0 3 7 (153284763115675) true = box27136_1_gram5_right := by decide +kernel

private theorem box27136_1_gram6_run : box27136_1_gram5_left.bind (run row27136Orientation.signs 0 0x0) = box27136_1_gram5_left :=
  run_from_zero row27136Orientation.signs 0 box27136_1_gram5_left

private def box27136_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram5_left 0 0 4 7 (-85872992000668) false).map Grid.toRows)
private def box27136_1_gram6_left : Option (Grid 12) := box27136_1_gram6_leftRows.map Grid.ofRows
private theorem box27136_1_gram6_left_eq : splitChild? row27136Orientation.signs box27136_1_gram5_left 0 0 4 7 (-85872992000668) false = box27136_1_gram6_left := by decide +kernel

private def box27136_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram5_left 0 0 4 7 (-85872992000668) true).map Grid.toRows)
private def box27136_1_gram6_right : Option (Grid 12) := box27136_1_gram6_rightRows.map Grid.ofRows
private theorem box27136_1_gram6_right_eq : splitChild? row27136Orientation.signs box27136_1_gram5_left 0 0 4 7 (-85872992000668) true = box27136_1_gram6_right := by decide +kernel

private def box27136_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram6_left.bind (run row27136Orientation.signs 12 0xb296b2a3927121903270a29797a471a4a194a97490747043))).map Grid.toRows)
private def box27136_1_gram7_run0 : Option (Grid 12) := box27136_1_gram7_run0Rows.map Grid.ofRows
private theorem box27136_1_gram7_run0_eq : (box27136_1_gram6_left.bind (run row27136Orientation.signs 12 0xb296b2a3927121903270a29797a471a4a194a97490747043)) = box27136_1_gram7_run0 := by decide +kernel

private theorem box27136_1_gram7_run : box27136_1_gram6_left.bind (run row27136Orientation.signs 12 0xb296b2a3927121903270a29797a471a4a194a97490747043) = box27136_1_gram7_run0 :=
  box27136_1_gram7_run0_eq

def box27136_1_gram7 : Tree 12 := .close 12 0xb296b2a3927121903270a29797a471a4a194a97490747043
private theorem box27136_1_gram7_checked : box27136_1_gram7.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27136_1_gram7_run (by decide +kernel)

private def box27136_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram6_right.bind (run row27136Orientation.signs 32 0x312032baa297b2969276769297819271213032baa297b296a9749174978192a771a4a29092a7a1b590439781a041a29093bab198a094a974a1749174b9a390439781a04193ba71a4a194a974))).map Grid.toRows)
private def box27136_1_gram8_run0 : Option (Grid 12) := box27136_1_gram8_run0Rows.map Grid.ofRows
private theorem box27136_1_gram8_run0_eq : (box27136_1_gram6_right.bind (run row27136Orientation.signs 32 0x312032baa297b2969276769297819271213032baa297b296a9749174978192a771a4a29092a7a1b590439781a041a29093bab198a094a974a1749174b9a390439781a04193ba71a4a194a974)) = box27136_1_gram8_run0 := by decide +kernel

private def box27136_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram8_run0.bind (run row27136Orientation.signs 6 0x312032baa297b29692767692))).map Grid.toRows)
private def box27136_1_gram8_run32 : Option (Grid 12) := box27136_1_gram8_run32Rows.map Grid.ofRows
private theorem box27136_1_gram8_run32_eq : (box27136_1_gram8_run0.bind (run row27136Orientation.signs 6 0x312032baa297b29692767692)) = box27136_1_gram8_run32 := by decide +kernel

private theorem box27136_1_gram8_run : box27136_1_gram6_right.bind (run row27136Orientation.signs 38 0x312032baa297b2969276769297819271213032baa297b296a9749174978192a771a4a29092a7a1b590439781a041a29093bab198a094a974a1749174b9a390439781a04193ba71a4a194a974) = box27136_1_gram8_run32 :=
  run_from_eq row27136Orientation.signs 32 6 0x312032baa297b2969276769297819271213032baa297b296a9749174978192a771a4a29092a7a1b590439781a041a29093bab198a094a974a1749174b9a390439781a04193ba71a4a194a974 box27136_1_gram8_run0_eq (box27136_1_gram8_run32_eq)

def box27136_1_gram8 : Tree 12 := .close 38 0x312032baa297b2969276769297819271213032baa297b296a9749174978192a771a4a29092a7a1b590439781a041a29093bab198a094a974a1749174b9a390439781a04193ba71a4a194a974
private theorem box27136_1_gram8_checked : box27136_1_gram8.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27136_1_gram8_run (by decide +kernel)

def box27136_1_gram6 : Tree 12 := .split 0 0x0 4 7 (-85872992000668) box27136_1_gram7 box27136_1_gram8
private theorem box27136_1_gram6_checked : box27136_1_gram6.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box27136_1_gram6_run box27136_1_gram6_left_eq box27136_1_gram6_right_eq box27136_1_gram7_checked box27136_1_gram8_checked

private def box27136_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram5_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_1_gram9_run0 : Option (Grid 12) := box27136_1_gram9_run0Rows.map Grid.ofRows
private theorem box27136_1_gram9_run0_eq : (box27136_1_gram5_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_1_gram9_run0 := by decide +kernel

private theorem box27136_1_gram9_run : box27136_1_gram5_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_1_gram9_run0 :=
  box27136_1_gram9_run0_eq

def box27136_1_gram9 : Tree 12 := .close 1 0x7043
private theorem box27136_1_gram9_checked : box27136_1_gram9.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box27136_1_gram9_run (by decide +kernel)

def box27136_1_gram5 : Tree 12 := .split 9 0xa2b3a1b5b9a393bab198b296b9a37194a974 3 7 (153284763115675) box27136_1_gram6 box27136_1_gram9
private theorem box27136_1_gram5_checked : box27136_1_gram5.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27136_1_gram5_run box27136_1_gram5_left_eq box27136_1_gram5_right_eq box27136_1_gram6_checked box27136_1_gram9_checked

private def box27136_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram4_right.bind (run row27136Orientation.signs 1 0x9374))).map Grid.toRows)
private def box27136_1_gram10_run0 : Option (Grid 12) := box27136_1_gram10_run0Rows.map Grid.ofRows
private theorem box27136_1_gram10_run0_eq : (box27136_1_gram4_right.bind (run row27136Orientation.signs 1 0x9374)) = box27136_1_gram10_run0 := by decide +kernel

private theorem box27136_1_gram10_run : box27136_1_gram4_right.bind (run row27136Orientation.signs 1 0x9374) = box27136_1_gram10_run0 :=
  box27136_1_gram10_run0_eq

private def box27136_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram10_run0 0 0 3 7 (158265958901298) false).map Grid.toRows)
private def box27136_1_gram10_left : Option (Grid 12) := box27136_1_gram10_leftRows.map Grid.ofRows
private theorem box27136_1_gram10_left_eq : splitChild? row27136Orientation.signs box27136_1_gram10_run0 0 0 3 7 (158265958901298) false = box27136_1_gram10_left := by decide +kernel

private def box27136_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram10_run0 0 0 3 7 (158265958901298) true).map Grid.toRows)
private def box27136_1_gram10_right : Option (Grid 12) := box27136_1_gram10_rightRows.map Grid.ofRows
private theorem box27136_1_gram10_right_eq : splitChild? row27136Orientation.signs box27136_1_gram10_run0 0 0 3 7 (158265958901298) true = box27136_1_gram10_right := by decide +kernel

private theorem box27136_1_gram11_run : box27136_1_gram10_left.bind (run row27136Orientation.signs 0 0x0) = box27136_1_gram10_left :=
  run_from_zero row27136Orientation.signs 0 box27136_1_gram10_left

private def box27136_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram10_left 0 0 4 7 (-38411486819983) false).map Grid.toRows)
private def box27136_1_gram11_left : Option (Grid 12) := box27136_1_gram11_leftRows.map Grid.ofRows
private theorem box27136_1_gram11_left_eq : splitChild? row27136Orientation.signs box27136_1_gram10_left 0 0 4 7 (-38411486819983) false = box27136_1_gram11_left := by decide +kernel

private def box27136_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram10_left 0 0 4 7 (-38411486819983) true).map Grid.toRows)
private def box27136_1_gram11_right : Option (Grid 12) := box27136_1_gram11_rightRows.map Grid.ofRows
private theorem box27136_1_gram11_right_eq : splitChild? row27136Orientation.signs box27136_1_gram10_left 0 0 4 7 (-38411486819983) true = box27136_1_gram11_right := by decide +kernel

private def box27136_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram11_left.bind (run row27136Orientation.signs 10 0x71a4b9a39043a04193baa1b5b198b9a3a194a974))).map Grid.toRows)
private def box27136_1_gram12_run0 : Option (Grid 12) := box27136_1_gram12_run0Rows.map Grid.ofRows
private theorem box27136_1_gram12_run0_eq : (box27136_1_gram11_left.bind (run row27136Orientation.signs 10 0x71a4b9a39043a04193baa1b5b198b9a3a194a974)) = box27136_1_gram12_run0 := by decide +kernel

private theorem box27136_1_gram12_run : box27136_1_gram11_left.bind (run row27136Orientation.signs 10 0x71a4b9a39043a04193baa1b5b198b9a3a194a974) = box27136_1_gram12_run0 :=
  box27136_1_gram12_run0_eq

private def box27136_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram12_run0 0 0 3 7 (135135560875757) false).map Grid.toRows)
private def box27136_1_gram12_left : Option (Grid 12) := box27136_1_gram12_leftRows.map Grid.ofRows
private theorem box27136_1_gram12_left_eq : splitChild? row27136Orientation.signs box27136_1_gram12_run0 0 0 3 7 (135135560875757) false = box27136_1_gram12_left := by decide +kernel

private def box27136_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram12_run0 0 0 3 7 (135135560875757) true).map Grid.toRows)
private def box27136_1_gram12_right : Option (Grid 12) := box27136_1_gram12_rightRows.map Grid.ofRows
private theorem box27136_1_gram12_right_eq : splitChild? row27136Orientation.signs box27136_1_gram12_run0 0 0 3 7 (135135560875757) true = box27136_1_gram12_right := by decide +kernel

private theorem box27136_1_gram13_run : box27136_1_gram12_left.bind (run row27136Orientation.signs 0 0x0) = box27136_1_gram12_left :=
  run_from_zero row27136Orientation.signs 0 box27136_1_gram12_left

private def box27136_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram12_left 0 0 4 7 (-50276863115154) false).map Grid.toRows)
private def box27136_1_gram13_left : Option (Grid 12) := box27136_1_gram13_leftRows.map Grid.ofRows
private theorem box27136_1_gram13_left_eq : splitChild? row27136Orientation.signs box27136_1_gram12_left 0 0 4 7 (-50276863115154) false = box27136_1_gram13_left := by decide +kernel

private def box27136_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram12_left 0 0 4 7 (-50276863115154) true).map Grid.toRows)
private def box27136_1_gram13_right : Option (Grid 12) := box27136_1_gram13_rightRows.map Grid.ofRows
private theorem box27136_1_gram13_right_eq : splitChild? row27136Orientation.signs box27136_1_gram12_left 0 0 4 7 (-50276863115154) true = box27136_1_gram13_right := by decide +kernel

private def box27136_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram13_left.bind (run row27136Orientation.signs 21 0x209792b6b29670949074b2a3ba53907297817041327071407130b3a971a470a4a094a974937490747043))).map Grid.toRows)
private def box27136_1_gram14_run0 : Option (Grid 12) := box27136_1_gram14_run0Rows.map Grid.ofRows
private theorem box27136_1_gram14_run0_eq : (box27136_1_gram13_left.bind (run row27136Orientation.signs 21 0x209792b6b29670949074b2a3ba53907297817041327071407130b3a971a470a4a094a974937490747043)) = box27136_1_gram14_run0 := by decide +kernel

private theorem box27136_1_gram14_run : box27136_1_gram13_left.bind (run row27136Orientation.signs 21 0x209792b6b29670949074b2a3ba53907297817041327071407130b3a971a470a4a094a974937490747043) = box27136_1_gram14_run0 :=
  box27136_1_gram14_run0_eq

def box27136_1_gram14 : Tree 12 := .close 21 0x209792b6b29670949074b2a3ba53907297817041327071407130b3a971a470a4a094a974937490747043
private theorem box27136_1_gram14_checked : box27136_1_gram14.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box27136_1_gram14_run (by decide +kernel)

private def box27136_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram13_right.bind (run row27136Orientation.signs 6 0xa043a3b9a097a97493747043))).map Grid.toRows)
private def box27136_1_gram15_run0 : Option (Grid 12) := box27136_1_gram15_run0Rows.map Grid.ofRows
private theorem box27136_1_gram15_run0_eq : (box27136_1_gram13_right.bind (run row27136Orientation.signs 6 0xa043a3b9a097a97493747043)) = box27136_1_gram15_run0 := by decide +kernel

private theorem box27136_1_gram15_run : box27136_1_gram13_right.bind (run row27136Orientation.signs 6 0xa043a3b9a097a97493747043) = box27136_1_gram15_run0 :=
  box27136_1_gram15_run0_eq

def box27136_1_gram15 : Tree 12 := .close 6 0xa043a3b9a097a97493747043
private theorem box27136_1_gram15_checked : box27136_1_gram15.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27136_1_gram15_run (by decide +kernel)

def box27136_1_gram13 : Tree 12 := .split 0 0x0 4 7 (-50276863115154) box27136_1_gram14 box27136_1_gram15
private theorem box27136_1_gram13_checked : box27136_1_gram13.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box27136_1_gram13_run box27136_1_gram13_left_eq box27136_1_gram13_right_eq box27136_1_gram14_checked box27136_1_gram15_checked

private def box27136_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram12_right.bind (run row27136Orientation.signs 32 0xb643b4a2ba92b4926492b3826472b96292818271423121306320321032ba60a942a7a697b2969276a6b3a2b363b2769271328291928182712130321032bab29692767692a6726372a07292712130321032bab296a2b392712180b29682739271218032108043607221807130b4988473827380737043))).map Grid.toRows)
private def box27136_1_gram16_run0 : Option (Grid 12) := box27136_1_gram16_run0Rows.map Grid.ofRows
private theorem box27136_1_gram16_run0_eq : (box27136_1_gram12_right.bind (run row27136Orientation.signs 32 0xb643b4a2ba92b4926492b3826472b96292818271423121306320321032ba60a942a7a697b2969276a6b3a2b363b2769271328291928182712130321032bab29692767692a6726372a07292712130321032bab296a2b392712180b29682739271218032108043607221807130b4988473827380737043)) = box27136_1_gram16_run0 := by decide +kernel

private def box27136_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram16_run0.bind (run row27136Orientation.signs 27 0xb643b4a2ba92b4926492b3826472b96292818271423121306320321032ba60a942a7a697b2969276a6b3a2b363b27692713282919281))).map Grid.toRows)
private def box27136_1_gram16_run32 : Option (Grid 12) := box27136_1_gram16_run32Rows.map Grid.ofRows
private theorem box27136_1_gram16_run32_eq : (box27136_1_gram16_run0.bind (run row27136Orientation.signs 27 0xb643b4a2ba92b4926492b3826472b96292818271423121306320321032ba60a942a7a697b2969276a6b3a2b363b27692713282919281)) = box27136_1_gram16_run32 := by decide +kernel

private theorem box27136_1_gram16_run : box27136_1_gram12_right.bind (run row27136Orientation.signs 59 0xb643b4a2ba92b4926492b3826472b96292818271423121306320321032ba60a942a7a697b2969276a6b3a2b363b2769271328291928182712130321032bab29692767692a6726372a07292712130321032bab296a2b392712180b29682739271218032108043607221807130b4988473827380737043) = box27136_1_gram16_run32 :=
  run_from_eq row27136Orientation.signs 32 27 0xb643b4a2ba92b4926492b3826472b96292818271423121306320321032ba60a942a7a697b2969276a6b3a2b363b2769271328291928182712130321032bab29692767692a6726372a07292712130321032bab296a2b392712180b29682739271218032108043607221807130b4988473827380737043 box27136_1_gram16_run0_eq (box27136_1_gram16_run32_eq)

def box27136_1_gram16 : Tree 12 := .close 59 0xb643b4a2ba92b4926492b3826472b96292818271423121306320321032ba60a942a7a697b2969276a6b3a2b363b2769271328291928182712130321032bab29692767692a6726372a07292712130321032bab296a2b392712180b29682739271218032108043607221807130b4988473827380737043
private theorem box27136_1_gram16_checked : box27136_1_gram16.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box27136_1_gram16_run (by decide +kernel)

def box27136_1_gram12 : Tree 12 := .split 10 0x71a4b9a39043a04193baa1b5b198b9a3a194a974 3 7 (135135560875757) box27136_1_gram13 box27136_1_gram16
private theorem box27136_1_gram12_checked : box27136_1_gram12.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box27136_1_gram12_run box27136_1_gram12_left_eq box27136_1_gram12_right_eq box27136_1_gram13_checked box27136_1_gram16_checked

private def box27136_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram11_right.bind (run row27136Orientation.signs 6 0x71a4a1b5b198b9a36497a974))).map Grid.toRows)
private def box27136_1_gram17_run0 : Option (Grid 12) := box27136_1_gram17_run0Rows.map Grid.ofRows
private theorem box27136_1_gram17_run0_eq : (box27136_1_gram11_right.bind (run row27136Orientation.signs 6 0x71a4a1b5b198b9a36497a974)) = box27136_1_gram17_run0 := by decide +kernel

private theorem box27136_1_gram17_run : box27136_1_gram11_right.bind (run row27136Orientation.signs 6 0x71a4a1b5b198b9a36497a974) = box27136_1_gram17_run0 :=
  box27136_1_gram17_run0_eq

private def box27136_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram17_run0 0 0 3 7 (135135560875757) false).map Grid.toRows)
private def box27136_1_gram17_left : Option (Grid 12) := box27136_1_gram17_leftRows.map Grid.ofRows
private theorem box27136_1_gram17_left_eq : splitChild? row27136Orientation.signs box27136_1_gram17_run0 0 0 3 7 (135135560875757) false = box27136_1_gram17_left := by decide +kernel

private def box27136_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram17_run0 0 0 3 7 (135135560875757) true).map Grid.toRows)
private def box27136_1_gram17_right : Option (Grid 12) := box27136_1_gram17_rightRows.map Grid.ofRows
private theorem box27136_1_gram17_right_eq : splitChild? row27136Orientation.signs box27136_1_gram17_run0 0 0 3 7 (135135560875757) true = box27136_1_gram17_right := by decide +kernel

private def box27136_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram17_left.bind (run row27136Orientation.signs 32 0x76907640649760977094906276323291928121306320321063b9b39863946074b9a382738143218084706470327093ba9374917490746074847382738073714370437130))).map Grid.toRows)
private def box27136_1_gram18_run0 : Option (Grid 12) := box27136_1_gram18_run0Rows.map Grid.ofRows
private theorem box27136_1_gram18_run0_eq : (box27136_1_gram17_left.bind (run row27136Orientation.signs 32 0x76907640649760977094906276323291928121306320321063b9b39863946074b9a382738143218084706470327093ba9374917490746074847382738073714370437130)) = box27136_1_gram18_run0 := by decide +kernel

private def box27136_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram18_run0.bind (run row27136Orientation.signs 2 0x76907640))).map Grid.toRows)
private def box27136_1_gram18_run32 : Option (Grid 12) := box27136_1_gram18_run32Rows.map Grid.ofRows
private theorem box27136_1_gram18_run32_eq : (box27136_1_gram18_run0.bind (run row27136Orientation.signs 2 0x76907640)) = box27136_1_gram18_run32 := by decide +kernel

private theorem box27136_1_gram18_run : box27136_1_gram17_left.bind (run row27136Orientation.signs 34 0x76907640649760977094906276323291928121306320321063b9b39863946074b9a382738143218084706470327093ba9374917490746074847382738073714370437130) = box27136_1_gram18_run32 :=
  run_from_eq row27136Orientation.signs 32 2 0x76907640649760977094906276323291928121306320321063b9b39863946074b9a382738143218084706470327093ba9374917490746074847382738073714370437130 box27136_1_gram18_run0_eq (box27136_1_gram18_run32_eq)

def box27136_1_gram18 : Tree 12 := .close 34 0x76907640649760977094906276323291928121306320321063b9b39863946074b9a382738143218084706470327093ba9374917490746074847382738073714370437130
private theorem box27136_1_gram18_checked : box27136_1_gram18.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box27136_1_gram18_run (by decide +kernel)

private def box27136_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram17_right.bind (run row27136Orientation.signs 12 0x927676929281218082733210b9a321807130937482738073))).map Grid.toRows)
private def box27136_1_gram19_run0 : Option (Grid 12) := box27136_1_gram19_run0Rows.map Grid.ofRows
private theorem box27136_1_gram19_run0_eq : (box27136_1_gram17_right.bind (run row27136Orientation.signs 12 0x927676929281218082733210b9a321807130937482738073)) = box27136_1_gram19_run0 := by decide +kernel

private theorem box27136_1_gram19_run : box27136_1_gram17_right.bind (run row27136Orientation.signs 12 0x927676929281218082733210b9a321807130937482738073) = box27136_1_gram19_run0 :=
  box27136_1_gram19_run0_eq

private def box27136_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram19_run0 0 0 4 7 (-26546110524812) false).map Grid.toRows)
private def box27136_1_gram19_left : Option (Grid 12) := box27136_1_gram19_leftRows.map Grid.ofRows
private theorem box27136_1_gram19_left_eq : splitChild? row27136Orientation.signs box27136_1_gram19_run0 0 0 4 7 (-26546110524812) false = box27136_1_gram19_left := by decide +kernel

private def box27136_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram19_run0 0 0 4 7 (-26546110524812) true).map Grid.toRows)
private def box27136_1_gram19_right : Option (Grid 12) := box27136_1_gram19_rightRows.map Grid.ofRows
private theorem box27136_1_gram19_right_eq : splitChild? row27136Orientation.signs box27136_1_gram19_run0 0 0 4 7 (-26546110524812) true = box27136_1_gram19_right := by decide +kernel

private def box27136_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram19_left.bind (run row27136Orientation.signs 32 0x742042bab4984297b2967094a2b3b9a3ba53708290628291978192818471827193402130321093ba32bab398b296927671a4a19491746074b9a37143904376928291927121809340713093ba649771a4a194a9749074847382738073704376923210))).map Grid.toRows)
private def box27136_1_gram20_run0 : Option (Grid 12) := box27136_1_gram20_run0Rows.map Grid.ofRows
private theorem box27136_1_gram20_run0_eq : (box27136_1_gram19_left.bind (run row27136Orientation.signs 32 0x742042bab4984297b2967094a2b3b9a3ba53708290628291978192818471827193402130321093ba32bab398b296927671a4a19491746074b9a37143904376928291927121809340713093ba649771a4a194a9749074847382738073704376923210)) = box27136_1_gram20_run0 := by decide +kernel

private def box27136_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram20_run0.bind (run row27136Orientation.signs 17 0x742042bab4984297b2967094a2b3b9a3ba5370829062829197819281847182719340))).map Grid.toRows)
private def box27136_1_gram20_run32 : Option (Grid 12) := box27136_1_gram20_run32Rows.map Grid.ofRows
private theorem box27136_1_gram20_run32_eq : (box27136_1_gram20_run0.bind (run row27136Orientation.signs 17 0x742042bab4984297b2967094a2b3b9a3ba5370829062829197819281847182719340)) = box27136_1_gram20_run32 := by decide +kernel

private theorem box27136_1_gram20_run : box27136_1_gram19_left.bind (run row27136Orientation.signs 49 0x742042bab4984297b2967094a2b3b9a3ba53708290628291978192818471827193402130321093ba32bab398b296927671a4a19491746074b9a37143904376928291927121809340713093ba649771a4a194a9749074847382738073704376923210) = box27136_1_gram20_run32 :=
  run_from_eq row27136Orientation.signs 32 17 0x742042bab4984297b2967094a2b3b9a3ba53708290628291978192818471827193402130321093ba32bab398b296927671a4a19491746074b9a37143904376928291927121809340713093ba649771a4a194a9749074847382738073704376923210 box27136_1_gram20_run0_eq (box27136_1_gram20_run32_eq)

def box27136_1_gram20 : Tree 12 := .close 49 0x742042bab4984297b2967094a2b3b9a3ba53708290628291978192818471827193402130321093ba32bab398b296927671a4a19491746074b9a37143904376928291927121809340713093ba649771a4a194a9749074847382738073704376923210
private theorem box27136_1_gram20_checked : box27136_1_gram20.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box27136_1_gram20_run (by decide +kernel)

private def box27136_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram19_right.bind (run row27136Orientation.signs 16 0x8094804390629271213032103287607484738291218084309174807371437043))).map Grid.toRows)
private def box27136_1_gram21_run0 : Option (Grid 12) := box27136_1_gram21_run0Rows.map Grid.ofRows
private theorem box27136_1_gram21_run0_eq : (box27136_1_gram19_right.bind (run row27136Orientation.signs 16 0x8094804390629271213032103287607484738291218084309174807371437043)) = box27136_1_gram21_run0 := by decide +kernel

private theorem box27136_1_gram21_run : box27136_1_gram19_right.bind (run row27136Orientation.signs 16 0x8094804390629271213032103287607484738291218084309174807371437043) = box27136_1_gram21_run0 :=
  box27136_1_gram21_run0_eq

def box27136_1_gram21 : Tree 12 := .close 16 0x8094804390629271213032103287607484738291218084309174807371437043
private theorem box27136_1_gram21_checked : box27136_1_gram21.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box27136_1_gram21_run (by decide +kernel)

def box27136_1_gram19 : Tree 12 := .split 12 0x927676929281218082733210b9a321807130937482738073 4 7 (-26546110524812) box27136_1_gram20 box27136_1_gram21
private theorem box27136_1_gram19_checked : box27136_1_gram19.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box27136_1_gram19_run box27136_1_gram19_left_eq box27136_1_gram19_right_eq box27136_1_gram20_checked box27136_1_gram21_checked

def box27136_1_gram17 : Tree 12 := .split 6 0x71a4a1b5b198b9a36497a974 3 7 (135135560875757) box27136_1_gram18 box27136_1_gram19
private theorem box27136_1_gram17_checked : box27136_1_gram17.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box27136_1_gram17_run box27136_1_gram17_left_eq box27136_1_gram17_right_eq box27136_1_gram18_checked box27136_1_gram19_checked

def box27136_1_gram11 : Tree 12 := .split 0 0x0 4 7 (-38411486819983) box27136_1_gram12 box27136_1_gram17
private theorem box27136_1_gram11_checked : box27136_1_gram11.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box27136_1_gram11_run box27136_1_gram11_left_eq box27136_1_gram11_right_eq box27136_1_gram12_checked box27136_1_gram17_checked

private def box27136_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram10_right.bind (run row27136Orientation.signs 11 0x82732130321021303210213032106072213032877043))).map Grid.toRows)
private def box27136_1_gram22_run0 : Option (Grid 12) := box27136_1_gram22_run0Rows.map Grid.ofRows
private theorem box27136_1_gram22_run0_eq : (box27136_1_gram10_right.bind (run row27136Orientation.signs 11 0x82732130321021303210213032106072213032877043)) = box27136_1_gram22_run0 := by decide +kernel

private theorem box27136_1_gram22_run : box27136_1_gram10_right.bind (run row27136Orientation.signs 11 0x82732130321021303210213032106072213032877043) = box27136_1_gram22_run0 :=
  box27136_1_gram22_run0_eq

private def box27136_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram22_run0 0 0 4 7 (-38411486819983) false).map Grid.toRows)
private def box27136_1_gram22_left : Option (Grid 12) := box27136_1_gram22_leftRows.map Grid.ofRows
private theorem box27136_1_gram22_left_eq : splitChild? row27136Orientation.signs box27136_1_gram22_run0 0 0 4 7 (-38411486819983) false = box27136_1_gram22_left := by decide +kernel

private def box27136_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram22_run0 0 0 4 7 (-38411486819983) true).map Grid.toRows)
private def box27136_1_gram22_right : Option (Grid 12) := box27136_1_gram22_rightRows.map Grid.ofRows
private theorem box27136_1_gram22_right_eq : splitChild? row27136Orientation.signs box27136_1_gram22_run0 0 0 4 7 (-38411486819983) true = box27136_1_gram22_right := by decide +kernel

private def box27136_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram22_left.bind (run row27136Orientation.signs 14 0x92b6b296b9a3b2a3928182713270734071407130a974a37493747043))).map Grid.toRows)
private def box27136_1_gram23_run0 : Option (Grid 12) := box27136_1_gram23_run0Rows.map Grid.ofRows
private theorem box27136_1_gram23_run0_eq : (box27136_1_gram22_left.bind (run row27136Orientation.signs 14 0x92b6b296b9a3b2a3928182713270734071407130a974a37493747043)) = box27136_1_gram23_run0 := by decide +kernel

private theorem box27136_1_gram23_run : box27136_1_gram22_left.bind (run row27136Orientation.signs 14 0x92b6b296b9a3b2a3928182713270734071407130a974a37493747043) = box27136_1_gram23_run0 :=
  box27136_1_gram23_run0_eq

def box27136_1_gram23 : Tree 12 := .close 14 0x92b6b296b9a3b2a3928182713270734071407130a974a37493747043
private theorem box27136_1_gram23_checked : box27136_1_gram23.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box27136_1_gram23_run (by decide +kernel)

private def box27136_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram22_right.bind (run row27136Orientation.signs 1 0x7143))).map Grid.toRows)
private def box27136_1_gram24_run0 : Option (Grid 12) := box27136_1_gram24_run0Rows.map Grid.ofRows
private theorem box27136_1_gram24_run0_eq : (box27136_1_gram22_right.bind (run row27136Orientation.signs 1 0x7143)) = box27136_1_gram24_run0 := by decide +kernel

private theorem box27136_1_gram24_run : box27136_1_gram22_right.bind (run row27136Orientation.signs 1 0x7143) = box27136_1_gram24_run0 :=
  box27136_1_gram24_run0_eq

private def box27136_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram24_run0 0 0 3 7 (181396356926838) false).map Grid.toRows)
private def box27136_1_gram24_left : Option (Grid 12) := box27136_1_gram24_leftRows.map Grid.ofRows
private theorem box27136_1_gram24_left_eq : splitChild? row27136Orientation.signs box27136_1_gram24_run0 0 0 3 7 (181396356926838) false = box27136_1_gram24_left := by decide +kernel

private def box27136_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_1_gram24_run0 0 0 3 7 (181396356926838) true).map Grid.toRows)
private def box27136_1_gram24_right : Option (Grid 12) := box27136_1_gram24_rightRows.map Grid.ofRows
private theorem box27136_1_gram24_right_eq : splitChild? row27136Orientation.signs box27136_1_gram24_run0 0 0 3 7 (181396356926838) true = box27136_1_gram24_right := by decide +kernel

private def box27136_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram24_left.bind (run row27136Orientation.signs 29 0x20877094807370828072976290628291928182712130321032879276607476928291928182712180649792768073714376929271827171407130))).map Grid.toRows)
private def box27136_1_gram25_run0 : Option (Grid 12) := box27136_1_gram25_run0Rows.map Grid.ofRows
private theorem box27136_1_gram25_run0_eq : (box27136_1_gram24_left.bind (run row27136Orientation.signs 29 0x20877094807370828072976290628291928182712130321032879276607476928291928182712180649792768073714376929271827171407130)) = box27136_1_gram25_run0 := by decide +kernel

private theorem box27136_1_gram25_run : box27136_1_gram24_left.bind (run row27136Orientation.signs 29 0x20877094807370828072976290628291928182712130321032879276607476928291928182712180649792768073714376929271827171407130) = box27136_1_gram25_run0 :=
  box27136_1_gram25_run0_eq

def box27136_1_gram25 : Tree 12 := .close 29 0x20877094807370828072976290628291928182712130321032879276607476928291928182712180649792768073714376929271827171407130
private theorem box27136_1_gram25_checked : box27136_1_gram25.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box27136_1_gram25_run (by decide +kernel)

private def box27136_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_1_gram24_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27136_1_gram26_run0 : Option (Grid 12) := box27136_1_gram26_run0Rows.map Grid.ofRows
private theorem box27136_1_gram26_run0_eq : (box27136_1_gram24_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_1_gram26_run0 := by decide +kernel

private theorem box27136_1_gram26_run : box27136_1_gram24_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_1_gram26_run0 :=
  box27136_1_gram26_run0_eq

def box27136_1_gram26 : Tree 12 := .close 1 0x7043
private theorem box27136_1_gram26_checked : box27136_1_gram26.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box27136_1_gram26_run (by decide +kernel)

def box27136_1_gram24 : Tree 12 := .split 1 0x7143 3 7 (181396356926838) box27136_1_gram25 box27136_1_gram26
private theorem box27136_1_gram24_checked : box27136_1_gram24.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box27136_1_gram24_run box27136_1_gram24_left_eq box27136_1_gram24_right_eq box27136_1_gram25_checked box27136_1_gram26_checked

def box27136_1_gram22 : Tree 12 := .split 11 0x82732130321021303210213032106072213032877043 4 7 (-38411486819983) box27136_1_gram23 box27136_1_gram24
private theorem box27136_1_gram22_checked : box27136_1_gram22.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box27136_1_gram22_run box27136_1_gram22_left_eq box27136_1_gram22_right_eq box27136_1_gram23_checked box27136_1_gram24_checked

def box27136_1_gram10 : Tree 12 := .split 1 0x9374 3 7 (158265958901298) box27136_1_gram11 box27136_1_gram22
private theorem box27136_1_gram10_checked : box27136_1_gram10.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27136_1_gram10_run box27136_1_gram10_left_eq box27136_1_gram10_right_eq box27136_1_gram11_checked box27136_1_gram22_checked

def box27136_1_gram4 : Tree 12 := .split 0 0x0 4 7 (-62142239410325) box27136_1_gram5 box27136_1_gram10
private theorem box27136_1_gram4_checked : box27136_1_gram4.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27136_1_gram4_run box27136_1_gram4_left_eq box27136_1_gram4_right_eq box27136_1_gram5_checked box27136_1_gram10_checked

def box27136_1_gram2 : Tree 12 := .split 0 0x0 3 7 (112005162850217) box27136_1_gram3 box27136_1_gram4
private theorem box27136_1_gram2_checked : box27136_1_gram2.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27136_1_gram2_run box27136_1_gram2_left_eq box27136_1_gram2_right_eq box27136_1_gram3_checked box27136_1_gram4_checked

def box27136_1_gram0 : Tree 12 := .split 10 0x3210213032109276769221309276ba53a0439041 4 7 (-109603744591010) box27136_1_gram1 box27136_1_gram2
private theorem box27136_1_gram0_checked : box27136_1_gram0.checkToFrom row27136Orientation.signs (fun _ => false) box27136_1_start = true :=
  Tree.checkToFrom_split_eq box27136_1_gram0_run box27136_1_gram0_left_eq box27136_1_gram0_right_eq box27136_1_gram1_checked box27136_1_gram2_checked

def box27136_1 : CoherenceTree 12 := .box box27136_1_gram0

theorem box27136_1_checked : box27136_1.withAngles row27136Pattern row27136Orientation.signs row27136Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27136Pattern) (s := row27136Orientation.signs) (cuts := row27136Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27136_1_gram0)
    box27136_1_start_eq box27136_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
