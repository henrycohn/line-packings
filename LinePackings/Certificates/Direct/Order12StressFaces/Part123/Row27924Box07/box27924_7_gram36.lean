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
private def box27924_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram18_right.bind (run row27924Orientation.signs 2 0xb8979783))).map Grid.toRows)
private def box27924_7_gram36_run0 : Option (Grid 12) := box27924_7_gram36_run0Rows.map Grid.ofRows
private theorem box27924_7_gram36_run0_eq : (box27924_7_gram18_right.bind (run row27924Orientation.signs 2 0xb8979783)) = box27924_7_gram36_run0 := by decide +kernel

private theorem box27924_7_gram36_run : box27924_7_gram18_right.bind (run row27924Orientation.signs 2 0xb8979783) = box27924_7_gram36_run0 :=
  box27924_7_gram36_run0_eq

private def box27924_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram36_run0 0 0 1 7 (-90722410586782) false).map Grid.toRows)
private def box27924_7_gram36_left : Option (Grid 12) := box27924_7_gram36_leftRows.map Grid.ofRows
private theorem box27924_7_gram36_left_eq : splitChild? row27924Orientation.signs box27924_7_gram36_run0 0 0 1 7 (-90722410586782) false = box27924_7_gram36_left := by decide +kernel

private def box27924_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram36_run0 0 0 1 7 (-90722410586782) true).map Grid.toRows)
private def box27924_7_gram36_right : Option (Grid 12) := box27924_7_gram36_rightRows.map Grid.ofRows
private theorem box27924_7_gram36_right_eq : splitChild? row27924Orientation.signs box27924_7_gram36_run0 0 0 1 7 (-90722410586782) true = box27924_7_gram36_right := by decide +kernel

private def box27924_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram36_left.bind (run row27924Orientation.signs 12 0x927321303210928321303210827350212130547182713271))).map Grid.toRows)
private def box27924_7_gram37_run0 : Option (Grid 12) := box27924_7_gram37_run0Rows.map Grid.ofRows
private theorem box27924_7_gram37_run0_eq : (box27924_7_gram36_left.bind (run row27924Orientation.signs 12 0x927321303210928321303210827350212130547182713271)) = box27924_7_gram37_run0 := by decide +kernel

private theorem box27924_7_gram37_run : box27924_7_gram36_left.bind (run row27924Orientation.signs 12 0x927321303210928321303210827350212130547182713271) = box27924_7_gram37_run0 :=
  box27924_7_gram37_run0_eq

private def box27924_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram37_run0 0 0 3 7 (79051115936339) false).map Grid.toRows)
private def box27924_7_gram37_left : Option (Grid 12) := box27924_7_gram37_leftRows.map Grid.ofRows
private theorem box27924_7_gram37_left_eq : splitChild? row27924Orientation.signs box27924_7_gram37_run0 0 0 3 7 (79051115936339) false = box27924_7_gram37_left := by decide +kernel

private def box27924_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram37_run0 0 0 3 7 (79051115936339) true).map Grid.toRows)
private def box27924_7_gram37_right : Option (Grid 12) := box27924_7_gram37_rightRows.map Grid.ofRows
private theorem box27924_7_gram37_right_eq : splitChild? row27924Orientation.signs box27924_7_gram37_run0 0 0 3 7 (79051115936339) true = box27924_7_gram37_right := by decide +kernel

private def box27924_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram37_left.bind (run row27924Orientation.signs 10 0x81939273917343508597b47597838273b7539152))).map Grid.toRows)
private def box27924_7_gram38_run0 : Option (Grid 12) := box27924_7_gram38_run0Rows.map Grid.ofRows
private theorem box27924_7_gram38_run0_eq : (box27924_7_gram37_left.bind (run row27924Orientation.signs 10 0x81939273917343508597b47597838273b7539152)) = box27924_7_gram38_run0 := by decide +kernel

private theorem box27924_7_gram38_run : box27924_7_gram37_left.bind (run row27924Orientation.signs 10 0x81939273917343508597b47597838273b7539152) = box27924_7_gram38_run0 :=
  box27924_7_gram38_run0_eq

private def box27924_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram38_run0 0 0 1 7 (-102318378772449) false).map Grid.toRows)
private def box27924_7_gram38_left : Option (Grid 12) := box27924_7_gram38_leftRows.map Grid.ofRows
private theorem box27924_7_gram38_left_eq : splitChild? row27924Orientation.signs box27924_7_gram38_run0 0 0 1 7 (-102318378772449) false = box27924_7_gram38_left := by decide +kernel

private def box27924_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram38_run0 0 0 1 7 (-102318378772449) true).map Grid.toRows)
private def box27924_7_gram38_right : Option (Grid 12) := box27924_7_gram38_rightRows.map Grid.ofRows
private theorem box27924_7_gram38_right_eq : splitChild? row27924Orientation.signs box27924_7_gram38_run0 0 0 1 7 (-102318378772449) true = box27924_7_gram38_right := by decide +kernel

private def box27924_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram38_left.bind (run row27924Orientation.signs 32 0xb2a6ba84b253b4a2ba62a28184714251ba21213032105287a2b6b2a6b475b175a184b8738573b27382738173b753a28184715341ba9021303210b097a084819391732173b07390738073b753547153714371827132717031))).map Grid.toRows)
private def box27924_7_gram39_run0 : Option (Grid 12) := box27924_7_gram39_run0Rows.map Grid.ofRows
private theorem box27924_7_gram39_run0_eq : (box27924_7_gram38_left.bind (run row27924Orientation.signs 32 0xb2a6ba84b253b4a2ba62a28184714251ba21213032105287a2b6b2a6b475b175a184b8738573b27382738173b753a28184715341ba9021303210b097a084819391732173b07390738073b753547153714371827132717031)) = box27924_7_gram39_run0 := by decide +kernel

private def box27924_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram39_run0.bind (run row27924Orientation.signs 12 0xb2a6ba84b253b4a2ba62a28184714251ba21213032105287))).map Grid.toRows)
private def box27924_7_gram39_run32 : Option (Grid 12) := box27924_7_gram39_run32Rows.map Grid.ofRows
private theorem box27924_7_gram39_run32_eq : (box27924_7_gram39_run0.bind (run row27924Orientation.signs 12 0xb2a6ba84b253b4a2ba62a28184714251ba21213032105287)) = box27924_7_gram39_run32 := by decide +kernel

private theorem box27924_7_gram39_run : box27924_7_gram38_left.bind (run row27924Orientation.signs 44 0xb2a6ba84b253b4a2ba62a28184714251ba21213032105287a2b6b2a6b475b175a184b8738573b27382738173b753a28184715341ba9021303210b097a084819391732173b07390738073b753547153714371827132717031) = box27924_7_gram39_run32 :=
  run_from_eq row27924Orientation.signs 32 12 0xb2a6ba84b253b4a2ba62a28184714251ba21213032105287a2b6b2a6b475b175a184b8738573b27382738173b753a28184715341ba9021303210b097a084819391732173b07390738073b753547153714371827132717031 box27924_7_gram39_run0_eq (box27924_7_gram39_run32_eq)

def box27924_7_gram39 : Tree 12 := .close 44 0xb2a6ba84b253b4a2ba62a28184714251ba21213032105287a2b6b2a6b475b175a184b8738573b27382738173b753a28184715341ba9021303210b097a084819391732173b07390738073b753547153714371827132717031
private theorem box27924_7_gram39_checked : box27924_7_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box27924_7_gram39_run (by decide +kernel)

private def box27924_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram38_right.bind (run row27924Orientation.signs 32 0x92b7b2a692a5a574a5b3ba53b753ba62a352a791a391a781a281b3975287a2b6b2a6a584a184a574a17495738573b273b753ba43a791a391a2818571847192715341b475a18491738173b753b4538471547153714371))).map Grid.toRows)
private def box27924_7_gram40_run0 : Option (Grid 12) := box27924_7_gram40_run0Rows.map Grid.ofRows
private theorem box27924_7_gram40_run0_eq : (box27924_7_gram38_right.bind (run row27924Orientation.signs 32 0x92b7b2a692a5a574a5b3ba53b753ba62a352a791a391a781a281b3975287a2b6b2a6a584a184a574a17495738573b273b753ba43a791a391a2818571847192715341b475a18491738173b753b4538471547153714371)) = box27924_7_gram40_run0 := by decide +kernel

private def box27924_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram40_run0.bind (run row27924Orientation.signs 11 0x92b7b2a692a5a574a5b3ba53b753ba62a352a791a391))).map Grid.toRows)
private def box27924_7_gram40_run32 : Option (Grid 12) := box27924_7_gram40_run32Rows.map Grid.ofRows
private theorem box27924_7_gram40_run32_eq : (box27924_7_gram40_run0.bind (run row27924Orientation.signs 11 0x92b7b2a692a5a574a5b3ba53b753ba62a352a791a391)) = box27924_7_gram40_run32 := by decide +kernel

private theorem box27924_7_gram40_run : box27924_7_gram38_right.bind (run row27924Orientation.signs 43 0x92b7b2a692a5a574a5b3ba53b753ba62a352a791a391a781a281b3975287a2b6b2a6a584a184a574a17495738573b273b753ba43a791a391a2818571847192715341b475a18491738173b753b4538471547153714371) = box27924_7_gram40_run32 :=
  run_from_eq row27924Orientation.signs 32 11 0x92b7b2a692a5a574a5b3ba53b753ba62a352a791a391a781a281b3975287a2b6b2a6a584a184a574a17495738573b273b753ba43a791a391a2818571847192715341b475a18491738173b753b4538471547153714371 box27924_7_gram40_run0_eq (box27924_7_gram40_run32_eq)

def box27924_7_gram40 : Tree 12 := .close 43 0x92b7b2a692a5a574a5b3ba53b753ba62a352a791a391a781a281b3975287a2b6b2a6a584a184a574a17495738573b273b753ba43a791a391a2818571847192715341b475a18491738173b753b4538471547153714371
private theorem box27924_7_gram40_checked : box27924_7_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram40_run (by decide +kernel)

def box27924_7_gram38 : Tree 12 := .split 10 0x81939273917343508597b47597838273b7539152 1 7 (-102318378772449) box27924_7_gram39 box27924_7_gram40
private theorem box27924_7_gram38_checked : box27924_7_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram38_run box27924_7_gram38_left_eq box27924_7_gram38_right_eq box27924_7_gram39_checked box27924_7_gram40_checked

private def box27924_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram37_right.bind (run row27924Orientation.signs 32 0xa174a793a3b2a1b2ba62b152b132a2815271ba21b321a39021303210a2b6b2a6b175a084a174819382739073b253a182ba62a062915260527032a281527140315321ba90a7904350213032105097b2a6a184a084819392738273b0739073b753b253a062915260527032a2815271403153215021ba904350213032105097a184a08481939573927382739173b073907380735271502121303210b7939783217391527032437132717031))).map Grid.toRows)
private def box27924_7_gram41_run0 : Option (Grid 12) := box27924_7_gram41_run0Rows.map Grid.ofRows
private theorem box27924_7_gram41_run0_eq : (box27924_7_gram37_right.bind (run row27924Orientation.signs 32 0xa174a793a3b2a1b2ba62b152b132a2815271ba21b321a39021303210a2b6b2a6b175a084a174819382739073b253a182ba62a062915260527032a281527140315321ba90a7904350213032105097b2a6a184a084819392738273b0739073b753b253a062915260527032a2815271403153215021ba904350213032105097a184a08481939573927382739173b073907380735271502121303210b7939783217391527032437132717031)) = box27924_7_gram41_run0 := by decide +kernel

private def box27924_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram41_run0.bind (run row27924Orientation.signs 32 0xa174a793a3b2a1b2ba62b152b132a2815271ba21b321a39021303210a2b6b2a6b175a084a174819382739073b253a182ba62a062915260527032a281527140315321ba90a7904350213032105097b2a6a184a084819392738273b0739073b753b253a062915260527032))).map Grid.toRows)
private def box27924_7_gram41_run32 : Option (Grid 12) := box27924_7_gram41_run32Rows.map Grid.ofRows
private theorem box27924_7_gram41_run32_eq : (box27924_7_gram41_run0.bind (run row27924Orientation.signs 32 0xa174a793a3b2a1b2ba62b152b132a2815271ba21b321a39021303210a2b6b2a6b175a084a174819382739073b253a182ba62a062915260527032a281527140315321ba90a7904350213032105097b2a6a184a084819392738273b0739073b753b253a062915260527032)) = box27924_7_gram41_run32 := by decide +kernel

private def box27924_7_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram41_run32.bind (run row27924Orientation.signs 21 0xa174a793a3b2a1b2ba62b152b132a2815271ba21b321a39021303210a2b6b2a6b175a084a17481938273))).map Grid.toRows)
private def box27924_7_gram41_run64 : Option (Grid 12) := box27924_7_gram41_run64Rows.map Grid.ofRows
private theorem box27924_7_gram41_run64_eq : (box27924_7_gram41_run32.bind (run row27924Orientation.signs 21 0xa174a793a3b2a1b2ba62b152b132a2815271ba21b321a39021303210a2b6b2a6b175a084a17481938273)) = box27924_7_gram41_run64 := by decide +kernel

private theorem box27924_7_gram41_run : box27924_7_gram37_right.bind (run row27924Orientation.signs 85 0xa174a793a3b2a1b2ba62b152b132a2815271ba21b321a39021303210a2b6b2a6b175a084a174819382739073b253a182ba62a062915260527032a281527140315321ba90a7904350213032105097b2a6a184a084819392738273b0739073b753b253a062915260527032a2815271403153215021ba904350213032105097a184a08481939573927382739173b073907380735271502121303210b7939783217391527032437132717031) = box27924_7_gram41_run64 :=
  run_from_eq row27924Orientation.signs 32 53 0xa174a793a3b2a1b2ba62b152b132a2815271ba21b321a39021303210a2b6b2a6b175a084a174819382739073b253a182ba62a062915260527032a281527140315321ba90a7904350213032105097b2a6a184a084819392738273b0739073b753b253a062915260527032a2815271403153215021ba904350213032105097a184a08481939573927382739173b073907380735271502121303210b7939783217391527032437132717031 box27924_7_gram41_run0_eq (run_from_eq row27924Orientation.signs 32 21 0xa174a793a3b2a1b2ba62b152b132a2815271ba21b321a39021303210a2b6b2a6b175a084a174819382739073b253a182ba62a062915260527032a281527140315321ba90a7904350213032105097b2a6a184a084819392738273b0739073b753b253a062915260527032 box27924_7_gram41_run32_eq (box27924_7_gram41_run64_eq))

def box27924_7_gram41 : Tree 12 := .close 85 0xa174a793a3b2a1b2ba62b152b132a2815271ba21b321a39021303210a2b6b2a6b175a084a174819382739073b253a182ba62a062915260527032a281527140315321ba90a7904350213032105097b2a6a184a084819392738273b0739073b753b253a062915260527032a2815271403153215021ba904350213032105097a184a08481939573927382739173b073907380735271502121303210b7939783217391527032437132717031
private theorem box27924_7_gram41_checked : box27924_7_gram41.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram41_run (by decide +kernel)

def box27924_7_gram37 : Tree 12 := .split 12 0x927321303210928321303210827350212130547182713271 3 7 (79051115936339) box27924_7_gram38 box27924_7_gram41
private theorem box27924_7_gram37_checked : box27924_7_gram37.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram37_run box27924_7_gram37_left_eq box27924_7_gram37_right_eq box27924_7_gram38_checked box27924_7_gram41_checked

private def box27924_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram36_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_7_gram42_run0 : Option (Grid 12) := box27924_7_gram42_run0Rows.map Grid.ofRows
private theorem box27924_7_gram42_run0_eq : (box27924_7_gram36_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_7_gram42_run0 := by decide +kernel

private theorem box27924_7_gram42_run : box27924_7_gram36_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_7_gram42_run0 :=
  box27924_7_gram42_run0_eq

private def box27924_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram42_run0 0 0 3 7 (79051115936339) false).map Grid.toRows)
private def box27924_7_gram42_left : Option (Grid 12) := box27924_7_gram42_leftRows.map Grid.ofRows
private theorem box27924_7_gram42_left_eq : splitChild? row27924Orientation.signs box27924_7_gram42_run0 0 0 3 7 (79051115936339) false = box27924_7_gram42_left := by decide +kernel

private def box27924_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram42_run0 0 0 3 7 (79051115936339) true).map Grid.toRows)
private def box27924_7_gram42_right : Option (Grid 12) := box27924_7_gram42_rightRows.map Grid.ofRows
private theorem box27924_7_gram42_right_eq : splitChild? row27924Orientation.signs box27924_7_gram42_run0 0 0 3 7 (79051115936339) true = box27924_7_gram42_right := by decide +kernel

private def box27924_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram42_left.bind (run row27924Orientation.signs 11 0xa174a791a174a791917392874375a184978382738173))).map Grid.toRows)
private def box27924_7_gram43_run0 : Option (Grid 12) := box27924_7_gram43_run0Rows.map Grid.ofRows
private theorem box27924_7_gram43_run0_eq : (box27924_7_gram42_left.bind (run row27924Orientation.signs 11 0xa174a791a174a791917392874375a184978382738173)) = box27924_7_gram43_run0 := by decide +kernel

private theorem box27924_7_gram43_run : box27924_7_gram42_left.bind (run row27924Orientation.signs 11 0xa174a791a174a791917392874375a184978382738173) = box27924_7_gram43_run0 :=
  box27924_7_gram43_run0_eq

private def box27924_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram43_run0 0 0 1 7 (-79126442401115) false).map Grid.toRows)
private def box27924_7_gram43_left : Option (Grid 12) := box27924_7_gram43_leftRows.map Grid.ofRows
private theorem box27924_7_gram43_left_eq : splitChild? row27924Orientation.signs box27924_7_gram43_run0 0 0 1 7 (-79126442401115) false = box27924_7_gram43_left := by decide +kernel

private def box27924_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram43_run0 0 0 1 7 (-79126442401115) true).map Grid.toRows)
private def box27924_7_gram43_right : Option (Grid 12) := box27924_7_gram43_rightRows.map Grid.ofRows
private theorem box27924_7_gram43_right_eq : splitChild? row27924Orientation.signs box27924_7_gram43_run0 0 0 1 7 (-79126442401115) true = box27924_7_gram43_right := by decide +kernel

private def box27924_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram43_left.bind (run row27924Orientation.signs 31 0x821021a9a2b6a174b27392738273ba53b753a352a791a391a281927153412190218092703270a574a1749173817390738073a79154714371927182717031))).map Grid.toRows)
private def box27924_7_gram44_run0 : Option (Grid 12) := box27924_7_gram44_run0Rows.map Grid.ofRows
private theorem box27924_7_gram44_run0_eq : (box27924_7_gram43_left.bind (run row27924Orientation.signs 31 0x821021a9a2b6a174b27392738273ba53b753a352a791a391a281927153412190218092703270a574a1749173817390738073a79154714371927182717031)) = box27924_7_gram44_run0 := by decide +kernel

private theorem box27924_7_gram44_run : box27924_7_gram43_left.bind (run row27924Orientation.signs 31 0x821021a9a2b6a174b27392738273ba53b753a352a791a391a281927153412190218092703270a574a1749173817390738073a79154714371927182717031) = box27924_7_gram44_run0 :=
  box27924_7_gram44_run0_eq

def box27924_7_gram44 : Tree 12 := .close 31 0x821021a9a2b6a174b27392738273ba53b753a352a791a391a281927153412190218092703270a574a1749173817390738073a79154714371927182717031
private theorem box27924_7_gram44_checked : box27924_7_gram44.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box27924_7_gram44_run (by decide +kernel)

private def box27924_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram43_right.bind (run row27924Orientation.signs 25 0x7321321021a9a2b692b6b2a6a174b27392732173ba53b753a253a352a791a39153413270a574a1749173a791547143717031))).map Grid.toRows)
private def box27924_7_gram45_run0 : Option (Grid 12) := box27924_7_gram45_run0Rows.map Grid.ofRows
private theorem box27924_7_gram45_run0_eq : (box27924_7_gram43_right.bind (run row27924Orientation.signs 25 0x7321321021a9a2b692b6b2a6a174b27392732173ba53b753a253a352a791a39153413270a574a1749173a791547143717031)) = box27924_7_gram45_run0 := by decide +kernel

private theorem box27924_7_gram45_run : box27924_7_gram43_right.bind (run row27924Orientation.signs 25 0x7321321021a9a2b692b6b2a6a174b27392732173ba53b753a253a352a791a39153413270a574a1749173a791547143717031) = box27924_7_gram45_run0 :=
  box27924_7_gram45_run0_eq

def box27924_7_gram45 : Tree 12 := .close 25 0x7321321021a9a2b692b6b2a6a174b27392732173ba53b753a253a352a791a39153413270a574a1749173a791547143717031
private theorem box27924_7_gram45_checked : box27924_7_gram45.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram45_run (by decide +kernel)

def box27924_7_gram43 : Tree 12 := .split 11 0xa174a791a174a791917392874375a184978382738173 1 7 (-79126442401115) box27924_7_gram44 box27924_7_gram45
private theorem box27924_7_gram43_checked : box27924_7_gram43.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box27924_7_gram43_run box27924_7_gram43_left_eq box27924_7_gram43_right_eq box27924_7_gram44_checked box27924_7_gram45_checked

private def box27924_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram42_right.bind (run row27924Orientation.signs 9 0x827332109573213092879783827381733271))).map Grid.toRows)
private def box27924_7_gram46_run0 : Option (Grid 12) := box27924_7_gram46_run0Rows.map Grid.ofRows
private theorem box27924_7_gram46_run0_eq : (box27924_7_gram42_right.bind (run row27924Orientation.signs 9 0x827332109573213092879783827381733271)) = box27924_7_gram46_run0 := by decide +kernel

private theorem box27924_7_gram46_run : box27924_7_gram42_right.bind (run row27924Orientation.signs 9 0x827332109573213092879783827381733271) = box27924_7_gram46_run0 :=
  box27924_7_gram46_run0_eq

private def box27924_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram46_run0 0 0 1 7 (-79126442401115) false).map Grid.toRows)
private def box27924_7_gram46_left : Option (Grid 12) := box27924_7_gram46_leftRows.map Grid.ofRows
private theorem box27924_7_gram46_left_eq : splitChild? row27924Orientation.signs box27924_7_gram46_run0 0 0 1 7 (-79126442401115) false = box27924_7_gram46_left := by decide +kernel

private def box27924_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_7_gram46_run0 0 0 1 7 (-79126442401115) true).map Grid.toRows)
private def box27924_7_gram46_right : Option (Grid 12) := box27924_7_gram46_rightRows.map Grid.ofRows
private theorem box27924_7_gram46_right_eq : splitChild? row27924Orientation.signs box27924_7_gram46_run0 0 0 1 7 (-79126442401115) true = box27924_7_gram46_right := by decide +kernel

private def box27924_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram46_left.bind (run row27924Orientation.signs 32 0xba62a281ba21a821213032b7a2b6b2a6b1758273ba53b253ba62a352b732a281527121303210a2b6b2a6a395a5748273ba53b753b253a781a281534121303210a395a784a184a574a391a7818471437121304375a784a184917381738471547153713271))).map Grid.toRows)
private def box27924_7_gram47_run0 : Option (Grid 12) := box27924_7_gram47_run0Rows.map Grid.ofRows
private theorem box27924_7_gram47_run0_eq : (box27924_7_gram46_left.bind (run row27924Orientation.signs 32 0xba62a281ba21a821213032b7a2b6b2a6b1758273ba53b253ba62a352b732a281527121303210a2b6b2a6a395a5748273ba53b753b253a781a281534121303210a395a784a184a574a391a7818471437121304375a784a184917381738471547153713271)) = box27924_7_gram47_run0 := by decide +kernel

private def box27924_7_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram47_run0.bind (run row27924Orientation.signs 18 0xba62a281ba21a821213032b7a2b6b2a6b1758273ba53b253ba62a352b732a28152712130))).map Grid.toRows)
private def box27924_7_gram47_run32 : Option (Grid 12) := box27924_7_gram47_run32Rows.map Grid.ofRows
private theorem box27924_7_gram47_run32_eq : (box27924_7_gram47_run0.bind (run row27924Orientation.signs 18 0xba62a281ba21a821213032b7a2b6b2a6b1758273ba53b253ba62a352b732a28152712130)) = box27924_7_gram47_run32 := by decide +kernel

private theorem box27924_7_gram47_run : box27924_7_gram46_left.bind (run row27924Orientation.signs 50 0xba62a281ba21a821213032b7a2b6b2a6b1758273ba53b253ba62a352b732a281527121303210a2b6b2a6a395a5748273ba53b753b253a781a281534121303210a395a784a184a574a391a7818471437121304375a784a184917381738471547153713271) = box27924_7_gram47_run32 :=
  run_from_eq row27924Orientation.signs 32 18 0xba62a281ba21a821213032b7a2b6b2a6b1758273ba53b253ba62a352b732a281527121303210a2b6b2a6a395a5748273ba53b753b253a781a281534121303210a395a784a184a574a391a7818471437121304375a784a184917381738471547153713271 box27924_7_gram47_run0_eq (box27924_7_gram47_run32_eq)

def box27924_7_gram47 : Tree 12 := .close 50 0xba62a281ba21a821213032b7a2b6b2a6b1758273ba53b253ba62a352b732a281527121303210a2b6b2a6a395a5748273ba53b753b253a781a281534121303210a395a784a184a574a391a7818471437121304375a784a184917381738471547153713271
private theorem box27924_7_gram47_checked : box27924_7_gram47.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram46_left = true :=
  Tree.checkToFrom_close_eq box27924_7_gram47_run (by decide +kernel)

private def box27924_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram46_right.bind (run row27924Orientation.signs 32 0xa721a790a740213032b7a2b6b2a6ba53a072ba62a352a781a2812190a2b692b6b2a6a395a084a574a174ba53b753b253ba62a352a791a28153414031b2a6a395ba84a784a184a574a17492738273ba53b253a791a391a2818471437121803270b4754375a184a574b8739173817390738073b753a781547153717031))).map Grid.toRows)
private def box27924_7_gram48_run0 : Option (Grid 12) := box27924_7_gram48_run0Rows.map Grid.ofRows
private theorem box27924_7_gram48_run0_eq : (box27924_7_gram46_right.bind (run row27924Orientation.signs 32 0xa721a790a740213032b7a2b6b2a6ba53a072ba62a352a781a2812190a2b692b6b2a6a395a084a574a174ba53b753b253ba62a352a791a28153414031b2a6a395ba84a784a184a574a17492738273ba53b253a791a391a2818471437121803270b4754375a184a574b8739173817390738073b753a781547153717031)) = box27924_7_gram48_run0 := by decide +kernel

private def box27924_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_7_gram48_run0.bind (run row27924Orientation.signs 30 0xa721a790a740213032b7a2b6b2a6ba53a072ba62a352a781a2812190a2b692b6b2a6a395a084a574a174ba53b753b253ba62a352a791a28153414031))).map Grid.toRows)
private def box27924_7_gram48_run32 : Option (Grid 12) := box27924_7_gram48_run32Rows.map Grid.ofRows
private theorem box27924_7_gram48_run32_eq : (box27924_7_gram48_run0.bind (run row27924Orientation.signs 30 0xa721a790a740213032b7a2b6b2a6ba53a072ba62a352a781a2812190a2b692b6b2a6a395a084a574a174ba53b753b253ba62a352a791a28153414031)) = box27924_7_gram48_run32 := by decide +kernel

private theorem box27924_7_gram48_run : box27924_7_gram46_right.bind (run row27924Orientation.signs 62 0xa721a790a740213032b7a2b6b2a6ba53a072ba62a352a781a2812190a2b692b6b2a6a395a084a574a174ba53b753b253ba62a352a791a28153414031b2a6a395ba84a784a184a574a17492738273ba53b253a791a391a2818471437121803270b4754375a184a574b8739173817390738073b753a781547153717031) = box27924_7_gram48_run32 :=
  run_from_eq row27924Orientation.signs 32 30 0xa721a790a740213032b7a2b6b2a6ba53a072ba62a352a781a2812190a2b692b6b2a6a395a084a574a174ba53b753b253ba62a352a791a28153414031b2a6a395ba84a784a184a574a17492738273ba53b253a791a391a2818471437121803270b4754375a184a574b8739173817390738073b753a781547153717031 box27924_7_gram48_run0_eq (box27924_7_gram48_run32_eq)

def box27924_7_gram48 : Tree 12 := .close 62 0xa721a790a740213032b7a2b6b2a6ba53a072ba62a352a781a2812190a2b692b6b2a6a395a084a574a174ba53b753b253ba62a352a791a28153414031b2a6a395ba84a784a184a574a17492738273ba53b253a791a391a2818471437121803270b4754375a184a574b8739173817390738073b753a781547153717031
private theorem box27924_7_gram48_checked : box27924_7_gram48.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box27924_7_gram48_run (by decide +kernel)

def box27924_7_gram46 : Tree 12 := .split 9 0x827332109573213092879783827381733271 1 7 (-79126442401115) box27924_7_gram47 box27924_7_gram48
private theorem box27924_7_gram46_checked : box27924_7_gram46.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram42_right = true :=
  Tree.checkToFrom_split_eq box27924_7_gram46_run box27924_7_gram46_left_eq box27924_7_gram46_right_eq box27924_7_gram47_checked box27924_7_gram48_checked

def box27924_7_gram42 : Tree 12 := .split 1 0x5471 3 7 (79051115936339) box27924_7_gram43 box27924_7_gram46
private theorem box27924_7_gram42_checked : box27924_7_gram42.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box27924_7_gram42_run box27924_7_gram42_left_eq box27924_7_gram42_right_eq box27924_7_gram43_checked box27924_7_gram46_checked

def box27924_7_gram36 : Tree 12 := .split 2 0xb8979783 1 7 (-90722410586782) box27924_7_gram37 box27924_7_gram42
theorem box27924_7_gram36_checked : box27924_7_gram36.checkToFrom row27924Orientation.signs (fun _ => false) box27924_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_7_gram36_run box27924_7_gram36_left_eq box27924_7_gram36_right_eq box27924_7_gram37_checked box27924_7_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
