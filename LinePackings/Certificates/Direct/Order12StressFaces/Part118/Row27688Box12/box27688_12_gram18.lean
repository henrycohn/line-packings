module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box12.Bounds

/-! # Gram checks for row 27688 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27688_12_gram18_run : box27688_12_gram17_left.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram17_left :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram17_left

private def box27688_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram17_left 0 0 3 7 (45519169368483) false).map Grid.toRows)
private def box27688_12_gram18_left : Option (Grid 12) := box27688_12_gram18_leftRows.map Grid.ofRows
private theorem box27688_12_gram18_left_eq : splitChild? row27688Orientation.signs box27688_12_gram17_left 0 0 3 7 (45519169368483) false = box27688_12_gram18_left := by decide +kernel

private def box27688_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram17_left 0 0 3 7 (45519169368483) true).map Grid.toRows)
private def box27688_12_gram18_right : Option (Grid 12) := box27688_12_gram18_rightRows.map Grid.ofRows
private theorem box27688_12_gram18_right_eq : splitChild? row27688Orientation.signs box27688_12_gram17_left 0 0 3 7 (45519169368483) true = box27688_12_gram18_right := by decide +kernel

private theorem box27688_12_gram19_run : box27688_12_gram18_left.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram18_left :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram18_left

private def box27688_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram18_left 0 0 1 7 (-104065979444149) false).map Grid.toRows)
private def box27688_12_gram19_left : Option (Grid 12) := box27688_12_gram19_leftRows.map Grid.ofRows
private theorem box27688_12_gram19_left_eq : splitChild? row27688Orientation.signs box27688_12_gram18_left 0 0 1 7 (-104065979444149) false = box27688_12_gram19_left := by decide +kernel

private def box27688_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram18_left 0 0 1 7 (-104065979444149) true).map Grid.toRows)
private def box27688_12_gram19_right : Option (Grid 12) := box27688_12_gram19_rightRows.map Grid.ofRows
private theorem box27688_12_gram19_right_eq : splitChild? row27688Orientation.signs box27688_12_gram18_left 0 0 1 7 (-104065979444149) true = box27688_12_gram19_right := by decide +kernel

private def box27688_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram19_left.bind (run row27688Orientation.signs 7 0xb1939173b3979740403143717031))).map Grid.toRows)
private def box27688_12_gram20_run0 : Option (Grid 12) := box27688_12_gram20_run0Rows.map Grid.ofRows
private theorem box27688_12_gram20_run0_eq : (box27688_12_gram19_left.bind (run row27688Orientation.signs 7 0xb1939173b3979740403143717031)) = box27688_12_gram20_run0 := by decide +kernel

private theorem box27688_12_gram20_run : box27688_12_gram19_left.bind (run row27688Orientation.signs 7 0xb1939173b3979740403143717031) = box27688_12_gram20_run0 :=
  box27688_12_gram20_run0_eq

private def box27688_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram20_run0 0 0 3 7 (36053665426470) false).map Grid.toRows)
private def box27688_12_gram20_left : Option (Grid 12) := box27688_12_gram20_leftRows.map Grid.ofRows
private theorem box27688_12_gram20_left_eq : splitChild? row27688Orientation.signs box27688_12_gram20_run0 0 0 3 7 (36053665426470) false = box27688_12_gram20_left := by decide +kernel

private def box27688_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram20_run0 0 0 3 7 (36053665426470) true).map Grid.toRows)
private def box27688_12_gram20_right : Option (Grid 12) := box27688_12_gram20_rightRows.map Grid.ofRows
private theorem box27688_12_gram20_right_eq : splitChild? row27688Orientation.signs box27688_12_gram20_run0 0 0 3 7 (36053665426470) true = box27688_12_gram20_right := by decide +kernel

private def box27688_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram20_left.bind (run row27688Orientation.signs 24 0x63b9b39776b2b37196709740b1a5b573b273b173907376b275a1b397b273a173403132709740b397a387607243717031))).map Grid.toRows)
private def box27688_12_gram21_run0 : Option (Grid 12) := box27688_12_gram21_run0Rows.map Grid.ofRows
private theorem box27688_12_gram21_run0_eq : (box27688_12_gram20_left.bind (run row27688Orientation.signs 24 0x63b9b39776b2b37196709740b1a5b573b273b173907376b275a1b397b273a173403132709740b397a387607243717031)) = box27688_12_gram21_run0 := by decide +kernel

private theorem box27688_12_gram21_run : box27688_12_gram20_left.bind (run row27688Orientation.signs 24 0x63b9b39776b2b37196709740b1a5b573b273b173907376b275a1b397b273a173403132709740b397a387607243717031) = box27688_12_gram21_run0 :=
  box27688_12_gram21_run0_eq

private def box27688_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram21_run0 0 0 1 7 (-109600109298413) false).map Grid.toRows)
private def box27688_12_gram21_left : Option (Grid 12) := box27688_12_gram21_leftRows.map Grid.ofRows
private theorem box27688_12_gram21_left_eq : splitChild? row27688Orientation.signs box27688_12_gram21_run0 0 0 1 7 (-109600109298413) false = box27688_12_gram21_left := by decide +kernel

private def box27688_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram21_run0 0 0 1 7 (-109600109298413) true).map Grid.toRows)
private def box27688_12_gram21_right : Option (Grid 12) := box27688_12_gram21_rightRows.map Grid.ofRows
private theorem box27688_12_gram21_right_eq : splitChild? row27688Orientation.signs box27688_12_gram21_run0 0 0 1 7 (-109600109298413) true = box27688_12_gram21_right := by decide +kernel

private def box27688_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram21_left.bind (run row27688Orientation.signs 32 0x21b661a5a673b273b1737632637063b7b39760737632974063b9b3979673b3714031637032709740632063b9b1a5a17321739073607343713271703196706320))).map Grid.toRows)
private def box27688_12_gram22_run0 : Option (Grid 12) := box27688_12_gram22_run0Rows.map Grid.ofRows
private theorem box27688_12_gram22_run0_eq : (box27688_12_gram21_left.bind (run row27688Orientation.signs 32 0x21b661a5a673b273b1737632637063b7b39760737632974063b9b3979673b3714031637032709740632063b9b1a5a17321739073607343713271703196706320)) = box27688_12_gram22_run0 := by decide +kernel

private theorem box27688_12_gram22_run : box27688_12_gram21_left.bind (run row27688Orientation.signs 32 0x21b661a5a673b273b1737632637063b7b39760737632974063b9b3979673b3714031637032709740632063b9b1a5a17321739073607343713271703196706320) = box27688_12_gram22_run0 :=
  box27688_12_gram22_run0_eq

def box27688_12_gram22 : Tree 12 := .close 32 0x21b661a5a673b273b1737632637063b7b39760737632974063b9b3979673b3714031637032709740632063b9b1a5a17321739073607343713271703196706320
private theorem box27688_12_gram22_checked : box27688_12_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram22_run (by decide +kernel)

private def box27688_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram21_right.bind (run row27688Orientation.signs 32 0x21b661a5b174b7a3b493a673b273a3527632b371a2515321637063b7b39752b6b1a5b573b27352736073a15276327532974063b9b397a28752b675a3b573b273827321739073637275a1b3714031967032709740b1a5a17390736073437170316320))).map Grid.toRows)
private def box27688_12_gram23_run0 : Option (Grid 12) := box27688_12_gram23_run0Rows.map Grid.ofRows
private theorem box27688_12_gram23_run0_eq : (box27688_12_gram21_right.bind (run row27688Orientation.signs 32 0x21b661a5b174b7a3b493a673b273a3527632b371a2515321637063b7b39752b6b1a5b573b27352736073a15276327532974063b9b397a28752b675a3b573b273827321739073637275a1b3714031967032709740b1a5a17390736073437170316320)) = box27688_12_gram23_run0 := by decide +kernel

private def box27688_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram23_run0.bind (run row27688Orientation.signs 17 0x21b661a5b174b7a3b493a673b273a3527632b371a2515321637063b7b39752b6b1a5))).map Grid.toRows)
private def box27688_12_gram23_run32 : Option (Grid 12) := box27688_12_gram23_run32Rows.map Grid.ofRows
private theorem box27688_12_gram23_run32_eq : (box27688_12_gram23_run0.bind (run row27688Orientation.signs 17 0x21b661a5b174b7a3b493a673b273a3527632b371a2515321637063b7b39752b6b1a5)) = box27688_12_gram23_run32 := by decide +kernel

private theorem box27688_12_gram23_run : box27688_12_gram21_right.bind (run row27688Orientation.signs 49 0x21b661a5b174b7a3b493a673b273a3527632b371a2515321637063b7b39752b6b1a5b573b27352736073a15276327532974063b9b397a28752b675a3b573b273827321739073637275a1b3714031967032709740b1a5a17390736073437170316320) = box27688_12_gram23_run32 :=
  run_from_eq row27688Orientation.signs 32 17 0x21b661a5b174b7a3b493a673b273a3527632b371a2515321637063b7b39752b6b1a5b573b27352736073a15276327532974063b9b397a28752b675a3b573b273827321739073637275a1b3714031967032709740b1a5a17390736073437170316320 box27688_12_gram23_run0_eq (box27688_12_gram23_run32_eq)

def box27688_12_gram23 : Tree 12 := .close 49 0x21b661a5b174b7a3b493a673b273a3527632b371a2515321637063b7b39752b6b1a5b573b27352736073a15276327532974063b9b397a28752b675a3b573b273827321739073637275a1b3714031967032709740b1a5a17390736073437170316320
private theorem box27688_12_gram23_checked : box27688_12_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram23_run (by decide +kernel)

def box27688_12_gram21 : Tree 12 := .split 24 0x63b9b39776b2b37196709740b1a5b573b273b173907376b275a1b397b273a173403132709740b397a387607243717031 1 7 (-109600109298413) box27688_12_gram22 box27688_12_gram23
private theorem box27688_12_gram21_checked : box27688_12_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram21_run box27688_12_gram21_left_eq box27688_12_gram21_right_eq box27688_12_gram22_checked box27688_12_gram23_checked

private def box27688_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram20_right.bind (run row27688Orientation.signs 19 0x735252b6b26575a3b573b2735371b3975287b37575a3827332709740a3879073327175317031))).map Grid.toRows)
private def box27688_12_gram24_run0 : Option (Grid 12) := box27688_12_gram24_run0Rows.map Grid.ofRows
private theorem box27688_12_gram24_run0_eq : (box27688_12_gram20_right.bind (run row27688Orientation.signs 19 0x735252b6b26575a3b573b2735371b3975287b37575a3827332709740a3879073327175317031)) = box27688_12_gram24_run0 := by decide +kernel

private theorem box27688_12_gram24_run : box27688_12_gram20_right.bind (run row27688Orientation.signs 19 0x735252b6b26575a3b573b2735371b3975287b37575a3827332709740a3879073327175317031) = box27688_12_gram24_run0 :=
  box27688_12_gram24_run0_eq

def box27688_12_gram24 : Tree 12 := .close 19 0x735252b6b26575a3b573b2735371b3975287b37575a3827332709740a3879073327175317031
private theorem box27688_12_gram24_checked : box27688_12_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram24_run (by decide +kernel)

def box27688_12_gram20 : Tree 12 := .split 7 0xb1939173b3979740403143717031 3 7 (36053665426470) box27688_12_gram21 box27688_12_gram24
private theorem box27688_12_gram20_checked : box27688_12_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram20_run box27688_12_gram20_left_eq box27688_12_gram20_right_eq box27688_12_gram21_checked box27688_12_gram24_checked

private def box27688_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram19_right.bind (run row27688Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27688_12_gram25_run0 : Option (Grid 12) := box27688_12_gram25_run0Rows.map Grid.ofRows
private theorem box27688_12_gram25_run0_eq : (box27688_12_gram19_right.bind (run row27688Orientation.signs 2 0x40314371)) = box27688_12_gram25_run0 := by decide +kernel

private theorem box27688_12_gram25_run : box27688_12_gram19_right.bind (run row27688Orientation.signs 2 0x40314371) = box27688_12_gram25_run0 :=
  box27688_12_gram25_run0_eq

private def box27688_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram25_run0 0 0 3 7 (36053665426470) false).map Grid.toRows)
private def box27688_12_gram25_left : Option (Grid 12) := box27688_12_gram25_leftRows.map Grid.ofRows
private theorem box27688_12_gram25_left_eq : splitChild? row27688Orientation.signs box27688_12_gram25_run0 0 0 3 7 (36053665426470) false = box27688_12_gram25_left := by decide +kernel

private def box27688_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram25_run0 0 0 3 7 (36053665426470) true).map Grid.toRows)
private def box27688_12_gram25_right : Option (Grid 12) := box27688_12_gram25_rightRows.map Grid.ofRows
private theorem box27688_12_gram25_right_eq : splitChild? row27688Orientation.signs box27688_12_gram25_run0 0 0 3 7 (36053665426470) true = box27688_12_gram25_right := by decide +kernel

private def box27688_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram25_left.bind (run row27688Orientation.signs 13 0xb573b397974075a3907375a140319740a387a187817343717031))).map Grid.toRows)
private def box27688_12_gram26_run0 : Option (Grid 12) := box27688_12_gram26_run0Rows.map Grid.ofRows
private theorem box27688_12_gram26_run0_eq : (box27688_12_gram25_left.bind (run row27688Orientation.signs 13 0xb573b397974075a3907375a140319740a387a187817343717031)) = box27688_12_gram26_run0 := by decide +kernel

private theorem box27688_12_gram26_run : box27688_12_gram25_left.bind (run row27688Orientation.signs 13 0xb573b397974075a3907375a140319740a387a187817343717031) = box27688_12_gram26_run0 :=
  box27688_12_gram26_run0_eq

private def box27688_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram26_run0 0 0 1 7 (-98531849589886) false).map Grid.toRows)
private def box27688_12_gram26_left : Option (Grid 12) := box27688_12_gram26_leftRows.map Grid.ofRows
private theorem box27688_12_gram26_left_eq : splitChild? row27688Orientation.signs box27688_12_gram26_run0 0 0 1 7 (-98531849589886) false = box27688_12_gram26_left := by decide +kernel

private def box27688_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram26_run0 0 0 1 7 (-98531849589886) true).map Grid.toRows)
private def box27688_12_gram26_right : Option (Grid 12) := box27688_12_gram26_rightRows.map Grid.ofRows
private theorem box27688_12_gram26_right_eq : splitChild? row27688Orientation.signs box27688_12_gram26_run0 0 0 1 7 (-98531849589886) true = box27688_12_gram26_right := by decide +kernel

private def box27688_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram26_left.bind (run row27688Orientation.signs 32 0xa25152b621a5b273a152b571b371b39752b6b1a5b573b273b1737532b3719740b397a28752b6b1a5b2738273527321739073403132709740a187904343717031))).map Grid.toRows)
private def box27688_12_gram27_run0 : Option (Grid 12) := box27688_12_gram27_run0Rows.map Grid.ofRows
private theorem box27688_12_gram27_run0_eq : (box27688_12_gram26_left.bind (run row27688Orientation.signs 32 0xa25152b621a5b273a152b571b371b39752b6b1a5b573b273b1737532b3719740b397a28752b6b1a5b2738273527321739073403132709740a187904343717031)) = box27688_12_gram27_run0 := by decide +kernel

private theorem box27688_12_gram27_run : box27688_12_gram26_left.bind (run row27688Orientation.signs 32 0xa25152b621a5b273a152b571b371b39752b6b1a5b573b273b1737532b3719740b397a28752b6b1a5b2738273527321739073403132709740a187904343717031) = box27688_12_gram27_run0 :=
  box27688_12_gram27_run0_eq

def box27688_12_gram27 : Tree 12 := .close 32 0xa25152b621a5b273a152b571b371b39752b6b1a5b573b273b1737532b3719740b397a28752b6b1a5b2738273527321739073403132709740a187904343717031
private theorem box27688_12_gram27_checked : box27688_12_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram27_run (by decide +kernel)

private def box27688_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram26_right.bind (run row27688Orientation.signs 32 0xa25152b621a5b273a152b571b39752b6b273b1737532b571b3719740b397a28752b6b1a5b27382735273b1732173904375a1b371403132709740a187b1a5a17343717031))).map Grid.toRows)
private def box27688_12_gram28_run0 : Option (Grid 12) := box27688_12_gram28_run0Rows.map Grid.ofRows
private theorem box27688_12_gram28_run0_eq : (box27688_12_gram26_right.bind (run row27688Orientation.signs 32 0xa25152b621a5b273a152b571b39752b6b273b1737532b571b3719740b397a28752b6b1a5b27382735273b1732173904375a1b371403132709740a187b1a5a17343717031)) = box27688_12_gram28_run0 := by decide +kernel

private def box27688_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram28_run0.bind (run row27688Orientation.signs 2 0xa25152b6))).map Grid.toRows)
private def box27688_12_gram28_run32 : Option (Grid 12) := box27688_12_gram28_run32Rows.map Grid.ofRows
private theorem box27688_12_gram28_run32_eq : (box27688_12_gram28_run0.bind (run row27688Orientation.signs 2 0xa25152b6)) = box27688_12_gram28_run32 := by decide +kernel

private theorem box27688_12_gram28_run : box27688_12_gram26_right.bind (run row27688Orientation.signs 34 0xa25152b621a5b273a152b571b39752b6b273b1737532b571b3719740b397a28752b6b1a5b27382735273b1732173904375a1b371403132709740a187b1a5a17343717031) = box27688_12_gram28_run32 :=
  run_from_eq row27688Orientation.signs 32 2 0xa25152b621a5b273a152b571b39752b6b273b1737532b571b3719740b397a28752b6b1a5b27382735273b1732173904375a1b371403132709740a187b1a5a17343717031 box27688_12_gram28_run0_eq (box27688_12_gram28_run32_eq)

def box27688_12_gram28 : Tree 12 := .close 34 0xa25152b621a5b273a152b571b39752b6b273b1737532b571b3719740b397a28752b6b1a5b27382735273b1732173904375a1b371403132709740a187b1a5a17343717031
private theorem box27688_12_gram28_checked : box27688_12_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram28_run (by decide +kernel)

def box27688_12_gram26 : Tree 12 := .split 13 0xb573b397974075a3907375a140319740a387a187817343717031 1 7 (-98531849589886) box27688_12_gram27 box27688_12_gram28
private theorem box27688_12_gram26_checked : box27688_12_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram26_run box27688_12_gram26_left_eq box27688_12_gram26_right_eq box27688_12_gram27_checked box27688_12_gram28_checked

private def box27688_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram25_right.bind (run row27688Orientation.signs 19 0x735252b6b573b2735273b397b3a575a3b5735371974075a39073403132709740a38743717031))).map Grid.toRows)
private def box27688_12_gram29_run0 : Option (Grid 12) := box27688_12_gram29_run0Rows.map Grid.ofRows
private theorem box27688_12_gram29_run0_eq : (box27688_12_gram25_right.bind (run row27688Orientation.signs 19 0x735252b6b573b2735273b397b3a575a3b5735371974075a39073403132709740a38743717031)) = box27688_12_gram29_run0 := by decide +kernel

private theorem box27688_12_gram29_run : box27688_12_gram25_right.bind (run row27688Orientation.signs 19 0x735252b6b573b2735273b397b3a575a3b5735371974075a39073403132709740a38743717031) = box27688_12_gram29_run0 :=
  box27688_12_gram29_run0_eq

def box27688_12_gram29 : Tree 12 := .close 19 0x735252b6b573b2735273b397b3a575a3b5735371974075a39073403132709740a38743717031
private theorem box27688_12_gram29_checked : box27688_12_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram29_run (by decide +kernel)

def box27688_12_gram25 : Tree 12 := .split 2 0x40314371 3 7 (36053665426470) box27688_12_gram26 box27688_12_gram29
private theorem box27688_12_gram25_checked : box27688_12_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram25_run box27688_12_gram25_left_eq box27688_12_gram25_right_eq box27688_12_gram26_checked box27688_12_gram29_checked

def box27688_12_gram19 : Tree 12 := .split 0 0x0 1 7 (-104065979444149) box27688_12_gram20 box27688_12_gram25
private theorem box27688_12_gram19_checked : box27688_12_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram19_run box27688_12_gram19_left_eq box27688_12_gram19_right_eq box27688_12_gram20_checked box27688_12_gram25_checked

private def box27688_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram18_right.bind (run row27688Orientation.signs 5 0x75a3537175a3a3873271))).map Grid.toRows)
private def box27688_12_gram30_run0 : Option (Grid 12) := box27688_12_gram30_run0Rows.map Grid.ofRows
private theorem box27688_12_gram30_run0_eq : (box27688_12_gram18_right.bind (run row27688Orientation.signs 5 0x75a3537175a3a3873271)) = box27688_12_gram30_run0 := by decide +kernel

private theorem box27688_12_gram30_run : box27688_12_gram18_right.bind (run row27688Orientation.signs 5 0x75a3537175a3a3873271) = box27688_12_gram30_run0 :=
  box27688_12_gram30_run0_eq

private def box27688_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram30_run0 0 0 1 7 (-104065979444149) false).map Grid.toRows)
private def box27688_12_gram30_left : Option (Grid 12) := box27688_12_gram30_leftRows.map Grid.ofRows
private theorem box27688_12_gram30_left_eq : splitChild? row27688Orientation.signs box27688_12_gram30_run0 0 0 1 7 (-104065979444149) false = box27688_12_gram30_left := by decide +kernel

private def box27688_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram30_run0 0 0 1 7 (-104065979444149) true).map Grid.toRows)
private def box27688_12_gram30_right : Option (Grid 12) := box27688_12_gram30_rightRows.map Grid.ofRows
private theorem box27688_12_gram30_right_eq : splitChild? row27688Orientation.signs box27688_12_gram30_run0 0 0 1 7 (-104065979444149) true = box27688_12_gram30_right := by decide +kernel

private def box27688_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram30_left.bind (run row27688Orientation.signs 15 0x73a5a385857375a873a885a753a7a38773a5a37575a38573537173517531))).map Grid.toRows)
private def box27688_12_gram31_run0 : Option (Grid 12) := box27688_12_gram31_run0Rows.map Grid.ofRows
private theorem box27688_12_gram31_run0_eq : (box27688_12_gram30_left.bind (run row27688Orientation.signs 15 0x73a5a385857375a873a885a753a7a38773a5a37575a38573537173517531)) = box27688_12_gram31_run0 := by decide +kernel

private theorem box27688_12_gram31_run : box27688_12_gram30_left.bind (run row27688Orientation.signs 15 0x73a5a385857375a873a885a753a7a38773a5a37575a38573537173517531) = box27688_12_gram31_run0 :=
  box27688_12_gram31_run0_eq

def box27688_12_gram31 : Tree 12 := .close 15 0x73a5a385857375a873a885a753a7a38773a5a37575a38573537173517531
private theorem box27688_12_gram31_checked : box27688_12_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram31_run (by decide +kernel)

private def box27688_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram30_right.bind (run row27688Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27688_12_gram32_run0 : Option (Grid 12) := box27688_12_gram32_run0Rows.map Grid.ofRows
private theorem box27688_12_gram32_run0_eq : (box27688_12_gram30_right.bind (run row27688Orientation.signs 2 0x40314371)) = box27688_12_gram32_run0 := by decide +kernel

private theorem box27688_12_gram32_run : box27688_12_gram30_right.bind (run row27688Orientation.signs 2 0x40314371) = box27688_12_gram32_run0 :=
  box27688_12_gram32_run0_eq

private def box27688_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram32_run0 0 0 3 7 (54984673310496) false).map Grid.toRows)
private def box27688_12_gram32_left : Option (Grid 12) := box27688_12_gram32_leftRows.map Grid.ofRows
private theorem box27688_12_gram32_left_eq : splitChild? row27688Orientation.signs box27688_12_gram32_run0 0 0 3 7 (54984673310496) false = box27688_12_gram32_left := by decide +kernel

private def box27688_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram32_run0 0 0 3 7 (54984673310496) true).map Grid.toRows)
private def box27688_12_gram32_right : Option (Grid 12) := box27688_12_gram32_rightRows.map Grid.ofRows
private theorem box27688_12_gram32_right_eq : splitChild? row27688Orientation.signs box27688_12_gram32_run0 0 0 3 7 (54984673310496) true = box27688_12_gram32_right := by decide +kernel

private def box27688_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram32_left.bind (run row27688Orientation.signs 24 0x52b6b265b573b2735273b39752b6b3a575a3b573b273537132709740b397b37575a39073537140319740a38743717031))).map Grid.toRows)
private def box27688_12_gram33_run0 : Option (Grid 12) := box27688_12_gram33_run0Rows.map Grid.ofRows
private theorem box27688_12_gram33_run0_eq : (box27688_12_gram32_left.bind (run row27688Orientation.signs 24 0x52b6b265b573b2735273b39752b6b3a575a3b573b273537132709740b397b37575a39073537140319740a38743717031)) = box27688_12_gram33_run0 := by decide +kernel

private theorem box27688_12_gram33_run : box27688_12_gram32_left.bind (run row27688Orientation.signs 24 0x52b6b265b573b2735273b39752b6b3a575a3b573b273537132709740b397b37575a39073537140319740a38743717031) = box27688_12_gram33_run0 :=
  box27688_12_gram33_run0_eq

def box27688_12_gram33 : Tree 12 := .close 24 0x52b6b265b573b2735273b39752b6b3a575a3b573b273537132709740b397b37575a39073537140319740a38743717031
private theorem box27688_12_gram33_checked : box27688_12_gram33.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box27688_12_gram33_run (by decide +kernel)

private def box27688_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram32_right.bind (run row27688Orientation.signs 4 0x73a553a7a3877531))).map Grid.toRows)
private def box27688_12_gram34_run0 : Option (Grid 12) := box27688_12_gram34_run0Rows.map Grid.ofRows
private theorem box27688_12_gram34_run0_eq : (box27688_12_gram32_right.bind (run row27688Orientation.signs 4 0x73a553a7a3877531)) = box27688_12_gram34_run0 := by decide +kernel

private theorem box27688_12_gram34_run : box27688_12_gram32_right.bind (run row27688Orientation.signs 4 0x73a553a7a3877531) = box27688_12_gram34_run0 :=
  box27688_12_gram34_run0_eq

def box27688_12_gram34 : Tree 12 := .close 4 0x73a553a7a3877531
private theorem box27688_12_gram34_checked : box27688_12_gram34.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box27688_12_gram34_run (by decide +kernel)

def box27688_12_gram32 : Tree 12 := .split 2 0x40314371 3 7 (54984673310496) box27688_12_gram33 box27688_12_gram34
private theorem box27688_12_gram32_checked : box27688_12_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram32_run box27688_12_gram32_left_eq box27688_12_gram32_right_eq box27688_12_gram33_checked box27688_12_gram34_checked

def box27688_12_gram30 : Tree 12 := .split 5 0x75a3537175a3a3873271 1 7 (-104065979444149) box27688_12_gram31 box27688_12_gram32
private theorem box27688_12_gram30_checked : box27688_12_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box27688_12_gram30_run box27688_12_gram30_left_eq box27688_12_gram30_right_eq box27688_12_gram31_checked box27688_12_gram32_checked

def box27688_12_gram18 : Tree 12 := .split 0 0x0 3 7 (45519169368483) box27688_12_gram19 box27688_12_gram30
theorem box27688_12_gram18_checked : box27688_12_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box27688_12_gram18_run box27688_12_gram18_left_eq box27688_12_gram18_right_eq box27688_12_gram19_checked box27688_12_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
