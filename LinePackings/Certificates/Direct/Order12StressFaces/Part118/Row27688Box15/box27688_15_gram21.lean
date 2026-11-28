module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

/-! # Gram checks for row 27688 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27688_15_gram21_run : box27688_15_gram20_left.bind (run row27688Orientation.signs 0 0x0) = box27688_15_gram20_left :=
  run_from_zero row27688Orientation.signs 0 box27688_15_gram20_left

private def box27688_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram20_left 0 0 1 7 (-104660670382451) false).map Grid.toRows)
private def box27688_15_gram21_left : Option (Grid 12) := box27688_15_gram21_leftRows.map Grid.ofRows
private theorem box27688_15_gram21_left_eq : splitChild? row27688Orientation.signs box27688_15_gram20_left 0 0 1 7 (-104660670382451) false = box27688_15_gram21_left := by decide +kernel

private def box27688_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram20_left 0 0 1 7 (-104660670382451) true).map Grid.toRows)
private def box27688_15_gram21_right : Option (Grid 12) := box27688_15_gram21_rightRows.map Grid.ofRows
private theorem box27688_15_gram21_right_eq : splitChild? row27688Orientation.signs box27688_15_gram20_left 0 0 1 7 (-104660670382451) true = box27688_15_gram21_right := by decide +kernel

private def box27688_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram21_left.bind (run row27688Orientation.signs 12 0xb39797409741403191434371437063718271327175317031))).map Grid.toRows)
private def box27688_15_gram22_run0 : Option (Grid 12) := box27688_15_gram22_run0Rows.map Grid.ofRows
private theorem box27688_15_gram22_run0_eq : (box27688_15_gram21_left.bind (run row27688Orientation.signs 12 0xb39797409741403191434371437063718271327175317031)) = box27688_15_gram22_run0 := by decide +kernel

private theorem box27688_15_gram22_run : box27688_15_gram21_left.bind (run row27688Orientation.signs 12 0xb39797409741403191434371437063718271327175317031) = box27688_15_gram22_run0 :=
  box27688_15_gram22_run0_eq

private def box27688_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram22_run0 0 0 3 7 (39229549071159) false).map Grid.toRows)
private def box27688_15_gram22_left : Option (Grid 12) := box27688_15_gram22_leftRows.map Grid.ofRows
private theorem box27688_15_gram22_left_eq : splitChild? row27688Orientation.signs box27688_15_gram22_run0 0 0 3 7 (39229549071159) false = box27688_15_gram22_left := by decide +kernel

private def box27688_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram22_run0 0 0 3 7 (39229549071159) true).map Grid.toRows)
private def box27688_15_gram22_right : Option (Grid 12) := box27688_15_gram22_rightRows.map Grid.ofRows
private theorem box27688_15_gram22_right_eq : splitChild? row27688Orientation.signs box27688_15_gram22_run0 0 0 3 7 (39229549071159) true = box27688_15_gram22_right := by decide +kernel

private def box27688_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram22_left.bind (run row27688Orientation.signs 19 0xb1a5b573b173b39797409073756397406320a173907340313270a387b1939143607243717031))).map Grid.toRows)
private def box27688_15_gram23_run0 : Option (Grid 12) := box27688_15_gram23_run0Rows.map Grid.ofRows
private theorem box27688_15_gram23_run0_eq : (box27688_15_gram22_left.bind (run row27688Orientation.signs 19 0xb1a5b573b173b39797409073756397406320a173907340313270a387b1939143607243717031)) = box27688_15_gram23_run0 := by decide +kernel

private theorem box27688_15_gram23_run : box27688_15_gram22_left.bind (run row27688Orientation.signs 19 0xb1a5b573b173b39797409073756397406320a173907340313270a387b1939143607243717031) = box27688_15_gram23_run0 :=
  box27688_15_gram23_run0_eq

private def box27688_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram23_run0 0 0 1 7 (-110002405984512) false).map Grid.toRows)
private def box27688_15_gram23_left : Option (Grid 12) := box27688_15_gram23_leftRows.map Grid.ofRows
private theorem box27688_15_gram23_left_eq : splitChild? row27688Orientation.signs box27688_15_gram23_run0 0 0 1 7 (-110002405984512) false = box27688_15_gram23_left := by decide +kernel

private def box27688_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram23_run0 0 0 1 7 (-110002405984512) true).map Grid.toRows)
private def box27688_15_gram23_right : Option (Grid 12) := box27688_15_gram23_rightRows.map Grid.ofRows
private theorem box27688_15_gram23_right_eq : splitChild? row27688Orientation.signs box27688_15_gram23_run0 0 0 1 7 (-110002405984512) true = box27688_15_gram23_right := by decide +kernel

private def box27688_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram23_left.bind (run row27688Orientation.signs 32 0x63b976327532b37163b9b1a596736073a152763263b952b69673b273b57163707632753263b9b39752b69673b27360737632b5716370974063b975a39673b173907360737563637063b9b397967376b26370974063b9b2769673b2739073607376b263b9b3979673b273b3719740213063b9b397a287b1a59673b57375a1b371827140316370327097406320a173817363714371327175317031))).map Grid.toRows)
private def box27688_15_gram24_run0 : Option (Grid 12) := box27688_15_gram24_run0Rows.map Grid.ofRows
private theorem box27688_15_gram24_run0_eq : (box27688_15_gram23_left.bind (run row27688Orientation.signs 32 0x63b976327532b37163b9b1a596736073a152763263b952b69673b273b57163707632753263b9b39752b69673b27360737632b5716370974063b975a39673b173907360737563637063b9b397967376b26370974063b9b2769673b2739073607376b263b9b3979673b273b3719740213063b9b397a287b1a59673b57375a1b371827140316370327097406320a173817363714371327175317031)) = box27688_15_gram24_run0 := by decide +kernel

private def box27688_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram24_run0.bind (run row27688Orientation.signs 32 0x63b976327532b37163b9b1a596736073a152763263b952b69673b273b57163707632753263b9b39752b69673b27360737632b5716370974063b975a39673b173907360737563637063b9b397967376b26370974063b9b2769673))).map Grid.toRows)
private def box27688_15_gram24_run32 : Option (Grid 12) := box27688_15_gram24_run32Rows.map Grid.ofRows
private theorem box27688_15_gram24_run32_eq : (box27688_15_gram24_run0.bind (run row27688Orientation.signs 32 0x63b976327532b37163b9b1a596736073a152763263b952b69673b273b57163707632753263b9b39752b69673b27360737632b5716370974063b975a39673b173907360737563637063b9b397967376b26370974063b9b2769673)) = box27688_15_gram24_run32 := by decide +kernel

private def box27688_15_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram24_run32.bind (run row27688Orientation.signs 13 0x63b976327532b37163b9b1a596736073a152763263b952b69673))).map Grid.toRows)
private def box27688_15_gram24_run64 : Option (Grid 12) := box27688_15_gram24_run64Rows.map Grid.ofRows
private theorem box27688_15_gram24_run64_eq : (box27688_15_gram24_run32.bind (run row27688Orientation.signs 13 0x63b976327532b37163b9b1a596736073a152763263b952b69673)) = box27688_15_gram24_run64 := by decide +kernel

private theorem box27688_15_gram24_run : box27688_15_gram23_left.bind (run row27688Orientation.signs 77 0x63b976327532b37163b9b1a596736073a152763263b952b69673b273b57163707632753263b9b39752b69673b27360737632b5716370974063b975a39673b173907360737563637063b9b397967376b26370974063b9b2769673b2739073607376b263b9b3979673b273b3719740213063b9b397a287b1a59673b57375a1b371827140316370327097406320a173817363714371327175317031) = box27688_15_gram24_run64 :=
  run_from_eq row27688Orientation.signs 32 45 0x63b976327532b37163b9b1a596736073a152763263b952b69673b273b57163707632753263b9b39752b69673b27360737632b5716370974063b975a39673b173907360737563637063b9b397967376b26370974063b9b2769673b2739073607376b263b9b3979673b273b3719740213063b9b397a287b1a59673b57375a1b371827140316370327097406320a173817363714371327175317031 box27688_15_gram24_run0_eq (run_from_eq row27688Orientation.signs 32 13 0x63b976327532b37163b9b1a596736073a152763263b952b69673b273b57163707632753263b9b39752b69673b27360737632b5716370974063b975a39673b173907360737563637063b9b397967376b26370974063b9b2769673 box27688_15_gram24_run32_eq (box27688_15_gram24_run64_eq))

private def box27688_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram24_run64 0 0 3 7 (34552960512380) false).map Grid.toRows)
private def box27688_15_gram24_left : Option (Grid 12) := box27688_15_gram24_leftRows.map Grid.ofRows
private theorem box27688_15_gram24_left_eq : splitChild? row27688Orientation.signs box27688_15_gram24_run64 0 0 3 7 (34552960512380) false = box27688_15_gram24_left := by decide +kernel

private def box27688_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram24_run64 0 0 3 7 (34552960512380) true).map Grid.toRows)
private def box27688_15_gram24_right : Option (Grid 12) := box27688_15_gram24_rightRows.map Grid.ofRows
private theorem box27688_15_gram24_right_eq : splitChild? row27688Orientation.signs box27688_15_gram24_run64 0 0 3 7 (34552960512380) true = box27688_15_gram24_right := by decide +kernel

private def box27688_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram24_left.bind (run row27688Orientation.signs 32 0xb1a5a165a673b1736173b7637632b371637063b760b7b397b097b1a5b7a3a173b0739073a1527632b3713270974063b9b397a387a28752b6b1a59673b2738273a17390737632b571b371703163703270))).map Grid.toRows)
private def box27688_15_gram25_run0 : Option (Grid 12) := box27688_15_gram25_run0Rows.map Grid.ofRows
private theorem box27688_15_gram25_run0_eq : (box27688_15_gram24_left.bind (run row27688Orientation.signs 32 0xb1a5a165a673b1736173b7637632b371637063b760b7b397b097b1a5b7a3a173b0739073a1527632b3713270974063b9b397a387a28752b6b1a59673b2738273a17390737632b571b371703163703270)) = box27688_15_gram25_run0 := by decide +kernel

private def box27688_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram25_run0.bind (run row27688Orientation.signs 8 0xb1a5a165a673b1736173b7637632b371))).map Grid.toRows)
private def box27688_15_gram25_run32 : Option (Grid 12) := box27688_15_gram25_run32Rows.map Grid.ofRows
private theorem box27688_15_gram25_run32_eq : (box27688_15_gram25_run0.bind (run row27688Orientation.signs 8 0xb1a5a165a673b1736173b7637632b371)) = box27688_15_gram25_run32 := by decide +kernel

private theorem box27688_15_gram25_run : box27688_15_gram24_left.bind (run row27688Orientation.signs 40 0xb1a5a165a673b1736173b7637632b371637063b760b7b397b097b1a5b7a3a173b0739073a1527632b3713270974063b9b397a387a28752b6b1a59673b2738273a17390737632b571b371703163703270) = box27688_15_gram25_run32 :=
  run_from_eq row27688Orientation.signs 32 8 0xb1a5a165a673b1736173b7637632b371637063b760b7b397b097b1a5b7a3a173b0739073a1527632b3713270974063b9b397a387a28752b6b1a59673b2738273a17390737632b571b371703163703270 box27688_15_gram25_run0_eq (box27688_15_gram25_run32_eq)

def box27688_15_gram25 : Tree 12 := .close 40 0xb1a5a165a673b1736173b7637632b371637063b760b7b397b097b1a5b7a3a173b0739073a1527632b3713270974063b9b397a387a28752b6b1a59673b2738273a17390737632b571b371703163703270
private theorem box27688_15_gram25_checked : box27688_15_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram25_run (by decide +kernel)

private def box27688_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram24_right.bind (run row27688Orientation.signs 8 0x21a5a173a387a28752b6b2738273b571))).map Grid.toRows)
private def box27688_15_gram26_run0 : Option (Grid 12) := box27688_15_gram26_run0Rows.map Grid.ofRows
private theorem box27688_15_gram26_run0_eq : (box27688_15_gram24_right.bind (run row27688Orientation.signs 8 0x21a5a173a387a28752b6b2738273b571)) = box27688_15_gram26_run0 := by decide +kernel

private theorem box27688_15_gram26_run : box27688_15_gram24_right.bind (run row27688Orientation.signs 8 0x21a5a173a387a28752b6b2738273b571) = box27688_15_gram26_run0 :=
  box27688_15_gram26_run0_eq

def box27688_15_gram26 : Tree 12 := .close 8 0x21a5a173a387a28752b6b2738273b571
private theorem box27688_15_gram26_checked : box27688_15_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram26_run (by decide +kernel)

def box27688_15_gram24 : Tree 12 := .split 77 0x63b976327532b37163b9b1a596736073a152763263b952b69673b273b57163707632753263b9b39752b69673b27360737632b5716370974063b975a39673b173907360737563637063b9b397967376b26370974063b9b2769673b2739073607376b263b9b3979673b273b3719740213063b9b397a287b1a59673b57375a1b371827140316370327097406320a173817363714371327175317031 3 7 (34552960512380) box27688_15_gram25 box27688_15_gram26
private theorem box27688_15_gram24_checked : box27688_15_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram24_run box27688_15_gram24_left_eq box27688_15_gram24_right_eq box27688_15_gram25_checked box27688_15_gram26_checked

private def box27688_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram23_right.bind (run row27688Orientation.signs 32 0x63b7b37661a5a6737632637063b760737632637063b7763263b7763263b7763263b9b397967376326370974063b99673907360737632637063b9b3979673607376326370974063b9b39796739073607376b26370974063b9b397b276b2739073607376b2b37196709740632063b9b397b1a5b573b273907375a1b3714031967032709740b1a5a17390736072b57143717031))).map Grid.toRows)
private def box27688_15_gram27_run0 : Option (Grid 12) := box27688_15_gram27_run0Rows.map Grid.ofRows
private theorem box27688_15_gram27_run0_eq : (box27688_15_gram23_right.bind (run row27688Orientation.signs 32 0x63b7b37661a5a6737632637063b760737632637063b7763263b7763263b7763263b9b397967376326370974063b99673907360737632637063b9b3979673607376326370974063b9b39796739073607376b26370974063b9b397b276b2739073607376b2b37196709740632063b9b397b1a5b573b273907375a1b3714031967032709740b1a5a17390736072b57143717031)) = box27688_15_gram27_run0 := by decide +kernel

private def box27688_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram27_run0.bind (run row27688Orientation.signs 32 0x63b7b37661a5a6737632637063b760737632637063b7763263b7763263b7763263b9b397967376326370974063b99673907360737632637063b9b3979673607376326370974063b9b39796739073607376b2))).map Grid.toRows)
private def box27688_15_gram27_run32 : Option (Grid 12) := box27688_15_gram27_run32Rows.map Grid.ofRows
private theorem box27688_15_gram27_run32_eq : (box27688_15_gram27_run0.bind (run row27688Orientation.signs 32 0x63b7b37661a5a6737632637063b760737632637063b7763263b7763263b7763263b9b397967376326370974063b99673907360737632637063b9b3979673607376326370974063b9b39796739073607376b2)) = box27688_15_gram27_run32 := by decide +kernel

private def box27688_15_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram27_run32.bind (run row27688Orientation.signs 9 0x63b7b37661a5a6737632637063b760737632))).map Grid.toRows)
private def box27688_15_gram27_run64 : Option (Grid 12) := box27688_15_gram27_run64Rows.map Grid.ofRows
private theorem box27688_15_gram27_run64_eq : (box27688_15_gram27_run32.bind (run row27688Orientation.signs 9 0x63b7b37661a5a6737632637063b760737632)) = box27688_15_gram27_run64 := by decide +kernel

private theorem box27688_15_gram27_run : box27688_15_gram23_right.bind (run row27688Orientation.signs 73 0x63b7b37661a5a6737632637063b760737632637063b7763263b7763263b7763263b9b397967376326370974063b99673907360737632637063b9b3979673607376326370974063b9b39796739073607376b26370974063b9b397b276b2739073607376b2b37196709740632063b9b397b1a5b573b273907375a1b3714031967032709740b1a5a17390736072b57143717031) = box27688_15_gram27_run64 :=
  run_from_eq row27688Orientation.signs 32 41 0x63b7b37661a5a6737632637063b760737632637063b7763263b7763263b7763263b9b397967376326370974063b99673907360737632637063b9b3979673607376326370974063b9b39796739073607376b26370974063b9b397b276b2739073607376b2b37196709740632063b9b397b1a5b573b273907375a1b3714031967032709740b1a5a17390736072b57143717031 box27688_15_gram27_run0_eq (run_from_eq row27688Orientation.signs 32 9 0x63b7b37661a5a6737632637063b760737632637063b7763263b7763263b7763263b9b397967376326370974063b99673907360737632637063b9b3979673607376326370974063b9b39796739073607376b2 box27688_15_gram27_run32_eq (box27688_15_gram27_run64_eq))

private def box27688_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram27_run64 0 0 3 7 (34552960512380) false).map Grid.toRows)
private def box27688_15_gram27_left : Option (Grid 12) := box27688_15_gram27_leftRows.map Grid.ofRows
private theorem box27688_15_gram27_left_eq : splitChild? row27688Orientation.signs box27688_15_gram27_run64 0 0 3 7 (34552960512380) false = box27688_15_gram27_left := by decide +kernel

private def box27688_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram27_run64 0 0 3 7 (34552960512380) true).map Grid.toRows)
private def box27688_15_gram27_right : Option (Grid 12) := box27688_15_gram27_rightRows.map Grid.ofRows
private theorem box27688_15_gram27_right_eq : splitChild? row27688Orientation.signs box27688_15_gram27_run64 0 0 3 7 (34552960512380) true = box27688_15_gram27_right := by decide +kernel

private def box27688_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram27_left.bind (run row27688Orientation.signs 10 0x71b9b17661a5a673a17391437632637143713270))).map Grid.toRows)
private def box27688_15_gram28_run0 : Option (Grid 12) := box27688_15_gram28_run0Rows.map Grid.ofRows
private theorem box27688_15_gram28_run0_eq : (box27688_15_gram27_left.bind (run row27688Orientation.signs 10 0x71b9b17661a5a673a17391437632637143713270)) = box27688_15_gram28_run0 := by decide +kernel

private theorem box27688_15_gram28_run : box27688_15_gram27_left.bind (run row27688Orientation.signs 10 0x71b9b17661a5a673a17391437632637143713270) = box27688_15_gram28_run0 :=
  box27688_15_gram28_run0_eq

def box27688_15_gram28 : Tree 12 := .close 10 0x71b9b17661a5a673a17391437632637143713270
private theorem box27688_15_gram28_checked : box27688_15_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram28_run (by decide +kernel)

private def box27688_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram27_right.bind (run row27688Orientation.signs 6 0x31a7a387a165a67361737632))).map Grid.toRows)
private def box27688_15_gram29_run0 : Option (Grid 12) := box27688_15_gram29_run0Rows.map Grid.ofRows
private theorem box27688_15_gram29_run0_eq : (box27688_15_gram27_right.bind (run row27688Orientation.signs 6 0x31a7a387a165a67361737632)) = box27688_15_gram29_run0 := by decide +kernel

private theorem box27688_15_gram29_run : box27688_15_gram27_right.bind (run row27688Orientation.signs 6 0x31a7a387a165a67361737632) = box27688_15_gram29_run0 :=
  box27688_15_gram29_run0_eq

def box27688_15_gram29 : Tree 12 := .close 6 0x31a7a387a165a67361737632
private theorem box27688_15_gram29_checked : box27688_15_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram29_run (by decide +kernel)

def box27688_15_gram27 : Tree 12 := .split 73 0x63b7b37661a5a6737632637063b760737632637063b7763263b7763263b7763263b9b397967376326370974063b99673907360737632637063b9b3979673607376326370974063b9b39796739073607376b26370974063b9b397b276b2739073607376b2b37196709740632063b9b397b1a5b573b273907375a1b3714031967032709740b1a5a17390736072b57143717031 3 7 (34552960512380) box27688_15_gram28 box27688_15_gram29
private theorem box27688_15_gram27_checked : box27688_15_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram27_run box27688_15_gram27_left_eq box27688_15_gram27_right_eq box27688_15_gram28_checked box27688_15_gram29_checked

def box27688_15_gram23 : Tree 12 := .split 19 0xb1a5b573b173b39797409073756397406320a173907340313270a387b1939143607243717031 1 7 (-110002405984512) box27688_15_gram24 box27688_15_gram27
private theorem box27688_15_gram23_checked : box27688_15_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram23_run box27688_15_gram23_left_eq box27688_15_gram23_right_eq box27688_15_gram24_checked box27688_15_gram27_checked

private def box27688_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram22_right.bind (run row27688Orientation.signs 17 0xb39797407051503175a390735371974075a34031a387508380734371327175317031))).map Grid.toRows)
private def box27688_15_gram30_run0 : Option (Grid 12) := box27688_15_gram30_run0Rows.map Grid.ofRows
private theorem box27688_15_gram30_run0_eq : (box27688_15_gram22_right.bind (run row27688Orientation.signs 17 0xb39797407051503175a390735371974075a34031a387508380734371327175317031)) = box27688_15_gram30_run0 := by decide +kernel

private theorem box27688_15_gram30_run : box27688_15_gram22_right.bind (run row27688Orientation.signs 17 0xb39797407051503175a390735371974075a34031a387508380734371327175317031) = box27688_15_gram30_run0 :=
  box27688_15_gram30_run0_eq

private def box27688_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram30_run0 0 0 1 7 (-110002405984512) false).map Grid.toRows)
private def box27688_15_gram30_left : Option (Grid 12) := box27688_15_gram30_leftRows.map Grid.ofRows
private theorem box27688_15_gram30_left_eq : splitChild? row27688Orientation.signs box27688_15_gram30_run0 0 0 1 7 (-110002405984512) false = box27688_15_gram30_left := by decide +kernel

private def box27688_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram30_run0 0 0 1 7 (-110002405984512) true).map Grid.toRows)
private def box27688_15_gram30_right : Option (Grid 12) := box27688_15_gram30_rightRows.map Grid.ofRows
private theorem box27688_15_gram30_right_eq : splitChild? row27688Orientation.signs box27688_15_gram30_run0 0 0 1 7 (-110002405984512) true = box27688_15_gram30_right := by decide +kernel

private def box27688_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram30_left.bind (run row27688Orientation.signs 18 0x52b6b265b573b273b3975287b37575a3b57382733270974085a753718271705175317031))).map Grid.toRows)
private def box27688_15_gram31_run0 : Option (Grid 12) := box27688_15_gram31_run0Rows.map Grid.ofRows
private theorem box27688_15_gram31_run0_eq : (box27688_15_gram30_left.bind (run row27688Orientation.signs 18 0x52b6b265b573b273b3975287b37575a3b57382733270974085a753718271705175317031)) = box27688_15_gram31_run0 := by decide +kernel

private theorem box27688_15_gram31_run : box27688_15_gram30_left.bind (run row27688Orientation.signs 18 0x52b6b265b573b273b3975287b37575a3b57382733270974085a753718271705175317031) = box27688_15_gram31_run0 :=
  box27688_15_gram31_run0_eq

def box27688_15_gram31 : Tree 12 := .close 18 0x52b6b265b573b273b3975287b37575a3b57382733270974085a753718271705175317031
private theorem box27688_15_gram31_checked : box27688_15_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram31_run (by decide +kernel)

private def box27688_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram30_right.bind (run row27688Orientation.signs 32 0xb265b573b273b753b5a27532b39752b6b265b573b2739740b397a287528752b6b375b26575a3b573b273827352739073537140313270974052b6b37575a3b5739073537143717031))).map Grid.toRows)
private def box27688_15_gram32_run0 : Option (Grid 12) := box27688_15_gram32_run0Rows.map Grid.ofRows
private theorem box27688_15_gram32_run0_eq : (box27688_15_gram30_right.bind (run row27688Orientation.signs 32 0xb265b573b273b753b5a27532b39752b6b265b573b2739740b397a287528752b6b375b26575a3b573b273827352739073537140313270974052b6b37575a3b5739073537143717031)) = box27688_15_gram32_run0 := by decide +kernel

private def box27688_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram32_run0.bind (run row27688Orientation.signs 4 0xb265b573b273b753))).map Grid.toRows)
private def box27688_15_gram32_run32 : Option (Grid 12) := box27688_15_gram32_run32Rows.map Grid.ofRows
private theorem box27688_15_gram32_run32_eq : (box27688_15_gram32_run0.bind (run row27688Orientation.signs 4 0xb265b573b273b753)) = box27688_15_gram32_run32 := by decide +kernel

private theorem box27688_15_gram32_run : box27688_15_gram30_right.bind (run row27688Orientation.signs 36 0xb265b573b273b753b5a27532b39752b6b265b573b2739740b397a287528752b6b375b26575a3b573b273827352739073537140313270974052b6b37575a3b5739073537143717031) = box27688_15_gram32_run32 :=
  run_from_eq row27688Orientation.signs 32 4 0xb265b573b273b753b5a27532b39752b6b265b573b2739740b397a287528752b6b375b26575a3b573b273827352739073537140313270974052b6b37575a3b5739073537143717031 box27688_15_gram32_run0_eq (box27688_15_gram32_run32_eq)

def box27688_15_gram32 : Tree 12 := .close 36 0xb265b573b273b753b5a27532b39752b6b265b573b2739740b397a287528752b6b375b26575a3b573b273827352739073537140313270974052b6b37575a3b5739073537143717031
private theorem box27688_15_gram32_checked : box27688_15_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram32_run (by decide +kernel)

def box27688_15_gram30 : Tree 12 := .split 17 0xb39797407051503175a390735371974075a34031a387508380734371327175317031 1 7 (-110002405984512) box27688_15_gram31 box27688_15_gram32
private theorem box27688_15_gram30_checked : box27688_15_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram30_run box27688_15_gram30_left_eq box27688_15_gram30_right_eq box27688_15_gram31_checked box27688_15_gram32_checked

def box27688_15_gram22 : Tree 12 := .split 12 0xb39797409741403191434371437063718271327175317031 3 7 (39229549071159) box27688_15_gram23 box27688_15_gram30
private theorem box27688_15_gram22_checked : box27688_15_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram22_run box27688_15_gram22_left_eq box27688_15_gram22_right_eq box27688_15_gram23_checked box27688_15_gram30_checked

private theorem box27688_15_gram33_run : box27688_15_gram21_right.bind (run row27688Orientation.signs 0 0x0) = box27688_15_gram21_right :=
  run_from_zero row27688Orientation.signs 0 box27688_15_gram21_right

private def box27688_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram21_right 0 0 3 7 (39229549071159) false).map Grid.toRows)
private def box27688_15_gram33_left : Option (Grid 12) := box27688_15_gram33_leftRows.map Grid.ofRows
private theorem box27688_15_gram33_left_eq : splitChild? row27688Orientation.signs box27688_15_gram21_right 0 0 3 7 (39229549071159) false = box27688_15_gram33_left := by decide +kernel

private def box27688_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram21_right 0 0 3 7 (39229549071159) true).map Grid.toRows)
private def box27688_15_gram33_right : Option (Grid 12) := box27688_15_gram33_rightRows.map Grid.ofRows
private theorem box27688_15_gram33_right_eq : splitChild? row27688Orientation.signs box27688_15_gram21_right 0 0 3 7 (39229549071159) true = box27688_15_gram33_right := by decide +kernel

private def box27688_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram33_left.bind (run row27688Orientation.signs 4 0x97314031a3874371))).map Grid.toRows)
private def box27688_15_gram34_run0 : Option (Grid 12) := box27688_15_gram34_run0Rows.map Grid.ofRows
private theorem box27688_15_gram34_run0_eq : (box27688_15_gram33_left.bind (run row27688Orientation.signs 4 0x97314031a3874371)) = box27688_15_gram34_run0 := by decide +kernel

private theorem box27688_15_gram34_run : box27688_15_gram33_left.bind (run row27688Orientation.signs 4 0x97314031a3874371) = box27688_15_gram34_run0 :=
  box27688_15_gram34_run0_eq

private def box27688_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram34_run0 0 0 1 7 (-99318934780391) false).map Grid.toRows)
private def box27688_15_gram34_left : Option (Grid 12) := box27688_15_gram34_leftRows.map Grid.ofRows
private theorem box27688_15_gram34_left_eq : splitChild? row27688Orientation.signs box27688_15_gram34_run0 0 0 1 7 (-99318934780391) false = box27688_15_gram34_left := by decide +kernel

private def box27688_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram34_run0 0 0 1 7 (-99318934780391) true).map Grid.toRows)
private def box27688_15_gram34_right : Option (Grid 12) := box27688_15_gram34_rightRows.map Grid.ofRows
private theorem box27688_15_gram34_right_eq : splitChild? row27688Orientation.signs box27688_15_gram34_run0 0 0 1 7 (-99318934780391) true = box27688_15_gram34_right := by decide +kernel

private def box27688_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram34_left.bind (run row27688Orientation.signs 32 0x63b76073763263b7763263b7763263b77632974063b9b39796737632637063b99673907360737632637063b99673607376b26370974063b996b7b397b2769073607376b2974063b9b2739073b371974096b7b397b1a5b573b17390739740b39775a39073637275a1403132709740a187b193a1739143904343717031))).map Grid.toRows)
private def box27688_15_gram35_run0 : Option (Grid 12) := box27688_15_gram35_run0Rows.map Grid.ofRows
private theorem box27688_15_gram35_run0_eq : (box27688_15_gram34_left.bind (run row27688Orientation.signs 32 0x63b76073763263b7763263b7763263b77632974063b9b39796737632637063b99673907360737632637063b99673607376b26370974063b996b7b397b2769073607376b2974063b9b2739073b371974096b7b397b1a5b573b17390739740b39775a39073637275a1403132709740a187b193a1739143904343717031)) = box27688_15_gram35_run0 := by decide +kernel

private def box27688_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram35_run0.bind (run row27688Orientation.signs 30 0x63b76073763263b7763263b7763263b77632974063b9b39796737632637063b99673907360737632637063b99673607376b26370974063b996b7b397))).map Grid.toRows)
private def box27688_15_gram35_run32 : Option (Grid 12) := box27688_15_gram35_run32Rows.map Grid.ofRows
private theorem box27688_15_gram35_run32_eq : (box27688_15_gram35_run0.bind (run row27688Orientation.signs 30 0x63b76073763263b7763263b7763263b77632974063b9b39796737632637063b99673907360737632637063b99673607376b26370974063b996b7b397)) = box27688_15_gram35_run32 := by decide +kernel

private theorem box27688_15_gram35_run : box27688_15_gram34_left.bind (run row27688Orientation.signs 62 0x63b76073763263b7763263b7763263b77632974063b9b39796737632637063b99673907360737632637063b99673607376b26370974063b996b7b397b2769073607376b2974063b9b2739073b371974096b7b397b1a5b573b17390739740b39775a39073637275a1403132709740a187b193a1739143904343717031) = box27688_15_gram35_run32 :=
  run_from_eq row27688Orientation.signs 32 30 0x63b76073763263b7763263b7763263b77632974063b9b39796737632637063b99673907360737632637063b99673607376b26370974063b996b7b397b2769073607376b2974063b9b2739073b371974096b7b397b1a5b573b17390739740b39775a39073637275a1403132709740a187b193a1739143904343717031 box27688_15_gram35_run0_eq (box27688_15_gram35_run32_eq)

private def box27688_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram35_run32 0 0 3 7 (34552960512380) false).map Grid.toRows)
private def box27688_15_gram35_left : Option (Grid 12) := box27688_15_gram35_leftRows.map Grid.ofRows
private theorem box27688_15_gram35_left_eq : splitChild? row27688Orientation.signs box27688_15_gram35_run32 0 0 3 7 (34552960512380) false = box27688_15_gram35_left := by decide +kernel

private def box27688_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram35_run32 0 0 3 7 (34552960512380) true).map Grid.toRows)
private def box27688_15_gram35_right : Option (Grid 12) := box27688_15_gram35_rightRows.map Grid.ofRows
private theorem box27688_15_gram35_right_eq : splitChild? row27688Orientation.signs box27688_15_gram35_run32 0 0 3 7 (34552960512380) true = box27688_15_gram35_right := by decide +kernel

private def box27688_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram35_left.bind (run row27688Orientation.signs 27 0x716575a36173a3b2763263715371b261327063b7b397a387a287b17661a5a6738273b173a1736173217375637632b371703163703270))).map Grid.toRows)
private def box27688_15_gram36_run0 : Option (Grid 12) := box27688_15_gram36_run0Rows.map Grid.ofRows
private theorem box27688_15_gram36_run0_eq : (box27688_15_gram35_left.bind (run row27688Orientation.signs 27 0x716575a36173a3b2763263715371b261327063b7b397a387a287b17661a5a6738273b173a1736173217375637632b371703163703270)) = box27688_15_gram36_run0 := by decide +kernel

private theorem box27688_15_gram36_run : box27688_15_gram35_left.bind (run row27688Orientation.signs 27 0x716575a36173a3b2763263715371b261327063b7b397a387a287b17661a5a6738273b173a1736173217375637632b371703163703270) = box27688_15_gram36_run0 :=
  box27688_15_gram36_run0_eq

def box27688_15_gram36 : Tree 12 := .close 27 0x716575a36173a3b2763263715371b261327063b7b397a387a287b17661a5a6738273b173a1736173217375637632b371703163703270
private theorem box27688_15_gram36_checked : box27688_15_gram36.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram36_run (by decide +kernel)

private def box27688_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram35_right.bind (run row27688Orientation.signs 18 0x763276517531327063b753a7a38761a575a3a673a1736173756376323271703163703270))).map Grid.toRows)
private def box27688_15_gram37_run0 : Option (Grid 12) := box27688_15_gram37_run0Rows.map Grid.ofRows
private theorem box27688_15_gram37_run0_eq : (box27688_15_gram35_right.bind (run row27688Orientation.signs 18 0x763276517531327063b753a7a38761a575a3a673a1736173756376323271703163703270)) = box27688_15_gram37_run0 := by decide +kernel

private theorem box27688_15_gram37_run : box27688_15_gram35_right.bind (run row27688Orientation.signs 18 0x763276517531327063b753a7a38761a575a3a673a1736173756376323271703163703270) = box27688_15_gram37_run0 :=
  box27688_15_gram37_run0_eq

def box27688_15_gram37 : Tree 12 := .close 18 0x763276517531327063b753a7a38761a575a3a673a1736173756376323271703163703270
private theorem box27688_15_gram37_checked : box27688_15_gram37.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram37_run (by decide +kernel)

def box27688_15_gram35 : Tree 12 := .split 62 0x63b76073763263b7763263b7763263b77632974063b9b39796737632637063b99673907360737632637063b99673607376b26370974063b996b7b397b2769073607376b2974063b9b2739073b371974096b7b397b1a5b573b17390739740b39775a39073637275a1403132709740a187b193a1739143904343717031 3 7 (34552960512380) box27688_15_gram36 box27688_15_gram37
private theorem box27688_15_gram35_checked : box27688_15_gram35.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram35_run box27688_15_gram35_left_eq box27688_15_gram35_right_eq box27688_15_gram36_checked box27688_15_gram37_checked

private def box27688_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram34_right.bind (run row27688Orientation.signs 32 0x637063b996b7b39752b660737632b571974063b996b7b397b273b1739073b3719740b397b1a5b573b173907375819740b3979043637275a1403132709740a187b1938173914343717031))).map Grid.toRows)
private def box27688_15_gram38_run0 : Option (Grid 12) := box27688_15_gram38_run0Rows.map Grid.ofRows
private theorem box27688_15_gram38_run0_eq : (box27688_15_gram34_right.bind (run row27688Orientation.signs 32 0x637063b996b7b39752b660737632b571974063b996b7b397b273b1739073b3719740b397b1a5b573b173907375819740b3979043637275a1403132709740a187b1938173914343717031)) = box27688_15_gram38_run0 := by decide +kernel

private def box27688_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram38_run0.bind (run row27688Orientation.signs 5 0x637063b996b7b39752b6))).map Grid.toRows)
private def box27688_15_gram38_run32 : Option (Grid 12) := box27688_15_gram38_run32Rows.map Grid.ofRows
private theorem box27688_15_gram38_run32_eq : (box27688_15_gram38_run0.bind (run row27688Orientation.signs 5 0x637063b996b7b39752b6)) = box27688_15_gram38_run32 := by decide +kernel

private theorem box27688_15_gram38_run : box27688_15_gram34_right.bind (run row27688Orientation.signs 37 0x637063b996b7b39752b660737632b571974063b996b7b397b273b1739073b3719740b397b1a5b573b173907375819740b3979043637275a1403132709740a187b1938173914343717031) = box27688_15_gram38_run32 :=
  run_from_eq row27688Orientation.signs 32 5 0x637063b996b7b39752b660737632b571974063b996b7b397b273b1739073b3719740b397b1a5b573b173907375819740b3979043637275a1403132709740a187b1938173914343717031 box27688_15_gram38_run0_eq (box27688_15_gram38_run32_eq)

private def box27688_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram38_run32 0 0 3 7 (34552960512380) false).map Grid.toRows)
private def box27688_15_gram38_left : Option (Grid 12) := box27688_15_gram38_leftRows.map Grid.ofRows
private theorem box27688_15_gram38_left_eq : splitChild? row27688Orientation.signs box27688_15_gram38_run32 0 0 3 7 (34552960512380) false = box27688_15_gram38_left := by decide +kernel

private def box27688_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram38_run32 0 0 3 7 (34552960512380) true).map Grid.toRows)
private def box27688_15_gram38_right : Option (Grid 12) := box27688_15_gram38_rightRows.map Grid.ofRows
private theorem box27688_15_gram38_right_eq : splitChild? row27688Orientation.signs box27688_15_gram38_run32 0 0 3 7 (34552960512380) true = box27688_15_gram38_right := by decide +kernel

private def box27688_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram38_left.bind (run row27688Orientation.signs 32 0x21b661a5a67575a3a673b273b173756376326321532163b761b7b39752b661a5b7a3a673b2737632b571b37175216370974063b7b39752b6b1a5b273b173a173217390736073763275a1b571b37140313270974063b9b397a387a187b1a59673b173a1738173907376327532b371437170313270))).map Grid.toRows)
private def box27688_15_gram39_run0 : Option (Grid 12) := box27688_15_gram39_run0Rows.map Grid.ofRows
private theorem box27688_15_gram39_run0_eq : (box27688_15_gram38_left.bind (run row27688Orientation.signs 32 0x21b661a5a67575a3a673b273b173756376326321532163b761b7b39752b661a5b7a3a673b2737632b571b37175216370974063b7b39752b6b1a5b273b173a173217390736073763275a1b571b37140313270974063b9b397a387a187b1a59673b173a1738173907376327532b371437170313270)) = box27688_15_gram39_run0 := by decide +kernel

private def box27688_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram39_run0.bind (run row27688Orientation.signs 26 0x21b661a5a67575a3a673b273b173756376326321532163b761b7b39752b661a5b7a3a673b2737632b571b37175216370974063b7))).map Grid.toRows)
private def box27688_15_gram39_run32 : Option (Grid 12) := box27688_15_gram39_run32Rows.map Grid.ofRows
private theorem box27688_15_gram39_run32_eq : (box27688_15_gram39_run0.bind (run row27688Orientation.signs 26 0x21b661a5a67575a3a673b273b173756376326321532163b761b7b39752b661a5b7a3a673b2737632b571b37175216370974063b7)) = box27688_15_gram39_run32 := by decide +kernel

private theorem box27688_15_gram39_run : box27688_15_gram38_left.bind (run row27688Orientation.signs 58 0x21b661a5a67575a3a673b273b173756376326321532163b761b7b39752b661a5b7a3a673b2737632b571b37175216370974063b7b39752b6b1a5b273b173a173217390736073763275a1b571b37140313270974063b9b397a387a187b1a59673b173a1738173907376327532b371437170313270) = box27688_15_gram39_run32 :=
  run_from_eq row27688Orientation.signs 32 26 0x21b661a5a67575a3a673b273b173756376326321532163b761b7b39752b661a5b7a3a673b2737632b571b37175216370974063b7b39752b6b1a5b273b173a173217390736073763275a1b571b37140313270974063b9b397a387a187b1a59673b173a1738173907376327532b371437170313270 box27688_15_gram39_run0_eq (box27688_15_gram39_run32_eq)

def box27688_15_gram39 : Tree 12 := .close 58 0x21b661a5a67575a3a673b273b173756376326321532163b761b7b39752b661a5b7a3a673b2737632b571b37175216370974063b7b39752b6b1a5b273b173a173217390736073763275a1b571b37140313270974063b9b397a387a187b1a59673b173a1738173907376327532b371437170313270
private theorem box27688_15_gram39_checked : box27688_15_gram39.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram39_run (by decide +kernel)

private def box27688_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram38_right.bind (run row27688Orientation.signs 25 0x528752b6b26575a3b2a3b57352737532b37153717521b397a28752b6b1a5b5a375a3b2738273a173217332709740a3877031))).map Grid.toRows)
private def box27688_15_gram40_run0 : Option (Grid 12) := box27688_15_gram40_run0Rows.map Grid.ofRows
private theorem box27688_15_gram40_run0_eq : (box27688_15_gram38_right.bind (run row27688Orientation.signs 25 0x528752b6b26575a3b2a3b57352737532b37153717521b397a28752b6b1a5b5a375a3b2738273a173217332709740a3877031)) = box27688_15_gram40_run0 := by decide +kernel

private theorem box27688_15_gram40_run : box27688_15_gram38_right.bind (run row27688Orientation.signs 25 0x528752b6b26575a3b2a3b57352737532b37153717521b397a28752b6b1a5b5a375a3b2738273a173217332709740a3877031) = box27688_15_gram40_run0 :=
  box27688_15_gram40_run0_eq

def box27688_15_gram40 : Tree 12 := .close 25 0x528752b6b26575a3b2a3b57352737532b37153717521b397a28752b6b1a5b5a375a3b2738273a173217332709740a3877031
private theorem box27688_15_gram40_checked : box27688_15_gram40.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram40_run (by decide +kernel)

def box27688_15_gram38 : Tree 12 := .split 37 0x637063b996b7b39752b660737632b571974063b996b7b397b273b1739073b3719740b397b1a5b573b173907375819740b3979043637275a1403132709740a187b1938173914343717031 3 7 (34552960512380) box27688_15_gram39 box27688_15_gram40
private theorem box27688_15_gram38_checked : box27688_15_gram38.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram38_run box27688_15_gram38_left_eq box27688_15_gram38_right_eq box27688_15_gram39_checked box27688_15_gram40_checked

def box27688_15_gram34 : Tree 12 := .split 4 0x97314031a3874371 1 7 (-99318934780391) box27688_15_gram35 box27688_15_gram38
private theorem box27688_15_gram34_checked : box27688_15_gram34.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram34_run box27688_15_gram34_left_eq box27688_15_gram34_right_eq box27688_15_gram35_checked box27688_15_gram38_checked

private def box27688_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram33_right.bind (run row27688Orientation.signs 8 0xb397974097314031a387437132717031))).map Grid.toRows)
private def box27688_15_gram41_run0 : Option (Grid 12) := box27688_15_gram41_run0Rows.map Grid.ofRows
private theorem box27688_15_gram41_run0_eq : (box27688_15_gram33_right.bind (run row27688Orientation.signs 8 0xb397974097314031a387437132717031)) = box27688_15_gram41_run0 := by decide +kernel

private theorem box27688_15_gram41_run : box27688_15_gram33_right.bind (run row27688Orientation.signs 8 0xb397974097314031a387437132717031) = box27688_15_gram41_run0 :=
  box27688_15_gram41_run0_eq

private def box27688_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram41_run0 0 0 1 7 (-99318934780391) false).map Grid.toRows)
private def box27688_15_gram41_left : Option (Grid 12) := box27688_15_gram41_leftRows.map Grid.ofRows
private theorem box27688_15_gram41_left_eq : splitChild? row27688Orientation.signs box27688_15_gram41_run0 0 0 1 7 (-99318934780391) false = box27688_15_gram41_left := by decide +kernel

private def box27688_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram41_run0 0 0 1 7 (-99318934780391) true).map Grid.toRows)
private def box27688_15_gram41_right : Option (Grid 12) := box27688_15_gram41_rightRows.map Grid.ofRows
private theorem box27688_15_gram41_right_eq : splitChild? row27688Orientation.signs box27688_15_gram41_run0 0 0 1 7 (-99318934780391) true = box27688_15_gram41_right := by decide +kernel

private def box27688_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram41_left.bind (run row27688Orientation.signs 32 0xa152a25152b621a5b265b573b273a1527532b39752b6b573b27352739740b397a287b3a575a3b573827321739073537140313270974075a3a17390734371827132717031))).map Grid.toRows)
private def box27688_15_gram42_run0 : Option (Grid 12) := box27688_15_gram42_run0Rows.map Grid.ofRows
private theorem box27688_15_gram42_run0_eq : (box27688_15_gram41_left.bind (run row27688Orientation.signs 32 0xa152a25152b621a5b265b573b273a1527532b39752b6b573b27352739740b397a287b3a575a3b573827321739073537140313270974075a3a17390734371827132717031)) = box27688_15_gram42_run0 := by decide +kernel

private def box27688_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram42_run0.bind (run row27688Orientation.signs 2 0xa152a251))).map Grid.toRows)
private def box27688_15_gram42_run32 : Option (Grid 12) := box27688_15_gram42_run32Rows.map Grid.ofRows
private theorem box27688_15_gram42_run32_eq : (box27688_15_gram42_run0.bind (run row27688Orientation.signs 2 0xa152a251)) = box27688_15_gram42_run32 := by decide +kernel

private theorem box27688_15_gram42_run : box27688_15_gram41_left.bind (run row27688Orientation.signs 34 0xa152a25152b621a5b265b573b273a1527532b39752b6b573b27352739740b397a287b3a575a3b573827321739073537140313270974075a3a17390734371827132717031) = box27688_15_gram42_run32 :=
  run_from_eq row27688Orientation.signs 32 2 0xa152a25152b621a5b265b573b273a1527532b39752b6b573b27352739740b397a287b3a575a3b573827321739073537140313270974075a3a17390734371827132717031 box27688_15_gram42_run0_eq (box27688_15_gram42_run32_eq)

def box27688_15_gram42 : Tree 12 := .close 34 0xa152a25152b621a5b265b573b273a1527532b39752b6b573b27352739740b397a287b3a575a3b573827321739073537140313270974075a3a17390734371827132717031
private theorem box27688_15_gram42_checked : box27688_15_gram42.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram42_run (by decide +kernel)

private def box27688_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram41_right.bind (run row27688Orientation.signs 32 0xb271b26121b6b1a561a5b193b273a653b3a2b562a652a152a3715371b2715271b261a251a6217521914063b952b6b1a561a521a5b37575a3a6739673b573b273b1736352a1527632753263b9b39752b69673b573b273527376b263525371974063b996b7b39752b6b3a5b1a575a3b573b2735273907353719740b397a287b3a575a3b57382732173904363725371827140313270974075a3a17381739143904343717031))).map Grid.toRows)
private def box27688_15_gram43_run0 : Option (Grid 12) := box27688_15_gram43_run0Rows.map Grid.ofRows
private theorem box27688_15_gram43_run0_eq : (box27688_15_gram41_right.bind (run row27688Orientation.signs 32 0xb271b26121b6b1a561a5b193b273a653b3a2b562a652a152a3715371b2715271b261a251a6217521914063b952b6b1a561a521a5b37575a3a6739673b573b273b1736352a1527632753263b9b39752b69673b573b273527376b263525371974063b996b7b39752b6b3a5b1a575a3b573b2735273907353719740b397a287b3a575a3b57382732173904363725371827140313270974075a3a17381739143904343717031)) = box27688_15_gram43_run0 := by decide +kernel

private def box27688_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram43_run0.bind (run row27688Orientation.signs 32 0xb271b26121b6b1a561a5b193b273a653b3a2b562a652a152a3715371b2715271b261a251a6217521914063b952b6b1a561a521a5b37575a3a6739673b573b273b1736352a1527632753263b9b39752b69673b573b273527376b263525371974063b996b7))).map Grid.toRows)
private def box27688_15_gram43_run32 : Option (Grid 12) := box27688_15_gram43_run32Rows.map Grid.ofRows
private theorem box27688_15_gram43_run32_eq : (box27688_15_gram43_run0.bind (run row27688Orientation.signs 32 0xb271b26121b6b1a561a5b193b273a653b3a2b562a652a152a3715371b2715271b261a251a6217521914063b952b6b1a561a521a5b37575a3a6739673b573b273b1736352a1527632753263b9b39752b69673b573b273527376b263525371974063b996b7)) = box27688_15_gram43_run32 := by decide +kernel

private def box27688_15_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram43_run32.bind (run row27688Orientation.signs 18 0xb271b26121b6b1a561a5b193b273a653b3a2b562a652a152a3715371b2715271b261a251))).map Grid.toRows)
private def box27688_15_gram43_run64 : Option (Grid 12) := box27688_15_gram43_run64Rows.map Grid.ofRows
private theorem box27688_15_gram43_run64_eq : (box27688_15_gram43_run32.bind (run row27688Orientation.signs 18 0xb271b26121b6b1a561a5b193b273a653b3a2b562a652a152a3715371b2715271b261a251)) = box27688_15_gram43_run64 := by decide +kernel

private theorem box27688_15_gram43_run : box27688_15_gram41_right.bind (run row27688Orientation.signs 82 0xb271b26121b6b1a561a5b193b273a653b3a2b562a652a152a3715371b2715271b261a251a6217521914063b952b6b1a561a521a5b37575a3a6739673b573b273b1736352a1527632753263b9b39752b69673b573b273527376b263525371974063b996b7b39752b6b3a5b1a575a3b573b2735273907353719740b397a287b3a575a3b57382732173904363725371827140313270974075a3a17381739143904343717031) = box27688_15_gram43_run64 :=
  run_from_eq row27688Orientation.signs 32 50 0xb271b26121b6b1a561a5b193b273a653b3a2b562a652a152a3715371b2715271b261a251a6217521914063b952b6b1a561a521a5b37575a3a6739673b573b273b1736352a1527632753263b9b39752b69673b573b273527376b263525371974063b996b7b39752b6b3a5b1a575a3b573b2735273907353719740b397a287b3a575a3b57382732173904363725371827140313270974075a3a17381739143904343717031 box27688_15_gram43_run0_eq (run_from_eq row27688Orientation.signs 32 18 0xb271b26121b6b1a561a5b193b273a653b3a2b562a652a152a3715371b2715271b261a251a6217521914063b952b6b1a561a521a5b37575a3a6739673b573b273b1736352a1527632753263b9b39752b69673b573b273527376b263525371974063b996b7 box27688_15_gram43_run32_eq (box27688_15_gram43_run64_eq))

def box27688_15_gram43 : Tree 12 := .close 82 0xb271b26121b6b1a561a5b193b273a653b3a2b562a652a152a3715371b2715271b261a251a6217521914063b952b6b1a561a521a5b37575a3a6739673b573b273b1736352a1527632753263b9b39752b69673b573b273527376b263525371974063b996b7b39752b6b3a5b1a575a3b573b2735273907353719740b397a287b3a575a3b57382732173904363725371827140313270974075a3a17381739143904343717031
private theorem box27688_15_gram43_checked : box27688_15_gram43.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram43_run (by decide +kernel)

def box27688_15_gram41 : Tree 12 := .split 8 0xb397974097314031a387437132717031 1 7 (-99318934780391) box27688_15_gram42 box27688_15_gram43
private theorem box27688_15_gram41_checked : box27688_15_gram41.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram41_run box27688_15_gram41_left_eq box27688_15_gram41_right_eq box27688_15_gram42_checked box27688_15_gram43_checked

def box27688_15_gram33 : Tree 12 := .split 0 0x0 3 7 (39229549071159) box27688_15_gram34 box27688_15_gram41
private theorem box27688_15_gram33_checked : box27688_15_gram33.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram33_run box27688_15_gram33_left_eq box27688_15_gram33_right_eq box27688_15_gram34_checked box27688_15_gram41_checked

def box27688_15_gram21 : Tree 12 := .split 0 0x0 1 7 (-104660670382451) box27688_15_gram22 box27688_15_gram33
theorem box27688_15_gram21_checked : box27688_15_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram21_run box27688_15_gram21_left_eq box27688_15_gram21_right_eq box27688_15_gram22_checked box27688_15_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
