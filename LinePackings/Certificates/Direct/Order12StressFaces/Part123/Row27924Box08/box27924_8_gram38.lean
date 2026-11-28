module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.Bounds

/-! # Gram checks for row 27924 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram18_right.bind (run row27924Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27924_8_gram38_run0 : Option (Grid 12) := box27924_8_gram38_run0Rows.map Grid.ofRows
private theorem box27924_8_gram38_run0_eq : (box27924_8_gram18_right.bind (run row27924Orientation.signs 1 0x9783)) = box27924_8_gram38_run0 := by decide +kernel

private theorem box27924_8_gram38_run : box27924_8_gram18_right.bind (run row27924Orientation.signs 1 0x9783) = box27924_8_gram38_run0 :=
  box27924_8_gram38_run0_eq

private def box27924_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram38_run0 0 0 1 7 (-90767060850871) false).map Grid.toRows)
private def box27924_8_gram38_left : Option (Grid 12) := box27924_8_gram38_leftRows.map Grid.ofRows
private theorem box27924_8_gram38_left_eq : splitChild? row27924Orientation.signs box27924_8_gram38_run0 0 0 1 7 (-90767060850871) false = box27924_8_gram38_left := by decide +kernel

private def box27924_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram38_run0 0 0 1 7 (-90767060850871) true).map Grid.toRows)
private def box27924_8_gram38_right : Option (Grid 12) := box27924_8_gram38_rightRows.map Grid.ofRows
private theorem box27924_8_gram38_right_eq : splitChild? row27924Orientation.signs box27924_8_gram38_run0 0 0 1 7 (-90767060850871) true = box27924_8_gram38_right := by decide +kernel

private def box27924_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram38_left.bind (run row27924Orientation.signs 12 0x213032109283502121303210213032109175547182713271))).map Grid.toRows)
private def box27924_8_gram39_run0 : Option (Grid 12) := box27924_8_gram39_run0Rows.map Grid.ofRows
private theorem box27924_8_gram39_run0_eq : (box27924_8_gram38_left.bind (run row27924Orientation.signs 12 0x213032109283502121303210213032109175547182713271)) = box27924_8_gram39_run0 := by decide +kernel

private theorem box27924_8_gram39_run : box27924_8_gram38_left.bind (run row27924Orientation.signs 12 0x213032109283502121303210213032109175547182713271) = box27924_8_gram39_run0 :=
  box27924_8_gram39_run0_eq

private def box27924_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram39_run0 0 0 3 7 (79914426982719) false).map Grid.toRows)
private def box27924_8_gram39_left : Option (Grid 12) := box27924_8_gram39_leftRows.map Grid.ofRows
private theorem box27924_8_gram39_left_eq : splitChild? row27924Orientation.signs box27924_8_gram39_run0 0 0 3 7 (79914426982719) false = box27924_8_gram39_left := by decide +kernel

private def box27924_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram39_run0 0 0 3 7 (79914426982719) true).map Grid.toRows)
private def box27924_8_gram39_right : Option (Grid 12) := box27924_8_gram39_rightRows.map Grid.ofRows
private theorem box27924_8_gram39_right_eq : splitChild? row27924Orientation.signs box27924_8_gram39_run0 0 0 3 7 (79914426982719) true = box27924_8_gram39_right := by decide +kernel

private def box27924_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram39_left.bind (run row27924Orientation.signs 5 0x92734350859797838273))).map Grid.toRows)
private def box27924_8_gram40_run0 : Option (Grid 12) := box27924_8_gram40_run0Rows.map Grid.ofRows
private theorem box27924_8_gram40_run0_eq : (box27924_8_gram39_left.bind (run row27924Orientation.signs 5 0x92734350859797838273)) = box27924_8_gram40_run0 := by decide +kernel

private theorem box27924_8_gram40_run : box27924_8_gram39_left.bind (run row27924Orientation.signs 5 0x92734350859797838273) = box27924_8_gram40_run0 :=
  box27924_8_gram40_run0_eq

private def box27924_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram40_run0 0 0 1 7 (-102189731926334) false).map Grid.toRows)
private def box27924_8_gram40_left : Option (Grid 12) := box27924_8_gram40_leftRows.map Grid.ofRows
private theorem box27924_8_gram40_left_eq : splitChild? row27924Orientation.signs box27924_8_gram40_run0 0 0 1 7 (-102189731926334) false = box27924_8_gram40_left := by decide +kernel

private def box27924_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram40_run0 0 0 1 7 (-102189731926334) true).map Grid.toRows)
private def box27924_8_gram40_right : Option (Grid 12) := box27924_8_gram40_rightRows.map Grid.ofRows
private theorem box27924_8_gram40_right_eq : splitChild? row27924Orientation.signs box27924_8_gram40_run0 0 0 1 7 (-102189731926334) true = box27924_8_gram40_right := by decide +kernel

private def box27924_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram40_left.bind (run row27924Orientation.signs 32 0x21a8a2b6a1848273b2538471ba9021303210b0975287a0848573817390738073b7537053a0626052a281847185415341403121305097a18481939573917354714371827132717031))).map Grid.toRows)
private def box27924_8_gram41_run0 : Option (Grid 12) := box27924_8_gram41_run0Rows.map Grid.ofRows
private theorem box27924_8_gram41_run0_eq : (box27924_8_gram40_left.bind (run row27924Orientation.signs 32 0x21a8a2b6a1848273b2538471ba9021303210b0975287a0848573817390738073b7537053a0626052a281847185415341403121305097a18481939573917354714371827132717031)) = box27924_8_gram41_run0 := by decide +kernel

private def box27924_8_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram41_run0.bind (run row27924Orientation.signs 4 0x21a8a2b6a1848273))).map Grid.toRows)
private def box27924_8_gram41_run32 : Option (Grid 12) := box27924_8_gram41_run32Rows.map Grid.ofRows
private theorem box27924_8_gram41_run32_eq : (box27924_8_gram41_run0.bind (run row27924Orientation.signs 4 0x21a8a2b6a1848273)) = box27924_8_gram41_run32 := by decide +kernel

private theorem box27924_8_gram41_run : box27924_8_gram40_left.bind (run row27924Orientation.signs 36 0x21a8a2b6a1848273b2538471ba9021303210b0975287a0848573817390738073b7537053a0626052a281847185415341403121305097a18481939573917354714371827132717031) = box27924_8_gram41_run32 :=
  run_from_eq row27924Orientation.signs 32 4 0x21a8a2b6a1848273b2538471ba9021303210b0975287a0848573817390738073b7537053a0626052a281847185415341403121305097a18481939573917354714371827132717031 box27924_8_gram41_run0_eq (box27924_8_gram41_run32_eq)

def box27924_8_gram41 : Tree 12 := .close 36 0x21a8a2b6a1848273b2538471ba9021303210b0975287a0848573817390738073b7537053a0626052a281847185415341403121305097a18481939573917354714371827132717031
private theorem box27924_8_gram41_checked : box27924_8_gram41.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box27924_8_gram41_run (by decide +kernel)

private def box27924_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram40_right.bind (run row27924Orientation.signs 32 0x321021a932b7a2b692b6b2a6a174ba53b253ba62a791a391a2815287b2a6a584a184a5748573b273b753ba43a791a391a281857184715341b475a18491738173b753547153714371))).map Grid.toRows)
private def box27924_8_gram42_run0 : Option (Grid 12) := box27924_8_gram42_run0Rows.map Grid.ofRows
private theorem box27924_8_gram42_run0_eq : (box27924_8_gram40_right.bind (run row27924Orientation.signs 32 0x321021a932b7a2b692b6b2a6a174ba53b253ba62a791a391a2815287b2a6a584a184a5748573b273b753ba43a791a391a281857184715341b475a18491738173b753547153714371)) = box27924_8_gram42_run0 := by decide +kernel

private def box27924_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram42_run0.bind (run row27924Orientation.signs 4 0x321021a932b7a2b6))).map Grid.toRows)
private def box27924_8_gram42_run32 : Option (Grid 12) := box27924_8_gram42_run32Rows.map Grid.ofRows
private theorem box27924_8_gram42_run32_eq : (box27924_8_gram42_run0.bind (run row27924Orientation.signs 4 0x321021a932b7a2b6)) = box27924_8_gram42_run32 := by decide +kernel

private theorem box27924_8_gram42_run : box27924_8_gram40_right.bind (run row27924Orientation.signs 36 0x321021a932b7a2b692b6b2a6a174ba53b253ba62a791a391a2815287b2a6a584a184a5748573b273b753ba43a791a391a281857184715341b475a18491738173b753547153714371) = box27924_8_gram42_run32 :=
  run_from_eq row27924Orientation.signs 32 4 0x321021a932b7a2b692b6b2a6a174ba53b253ba62a791a391a2815287b2a6a584a184a5748573b273b753ba43a791a391a281857184715341b475a18491738173b753547153714371 box27924_8_gram42_run0_eq (box27924_8_gram42_run32_eq)

def box27924_8_gram42 : Tree 12 := .close 36 0x321021a932b7a2b692b6b2a6a174ba53b253ba62a791a391a2815287b2a6a584a184a5748573b273b753ba43a791a391a281857184715341b475a18491738173b753547153714371
private theorem box27924_8_gram42_checked : box27924_8_gram42.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram42_run (by decide +kernel)

def box27924_8_gram40 : Tree 12 := .split 5 0x92734350859797838273 1 7 (-102189731926334) box27924_8_gram41 box27924_8_gram42
private theorem box27924_8_gram40_checked : box27924_8_gram40.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram40_run box27924_8_gram40_left_eq box27924_8_gram40_right_eq box27924_8_gram41_checked box27924_8_gram42_checked

private def box27924_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram39_right.bind (run row27924Orientation.signs 32 0xa193a3b291a2a182ba62b3528132a281ba21a821a2b6b2a6b175a174928392738273b253a182ba62a28152715321ba90a79021303210b2a6a184a08481938273b0739073b753b253a062915260527032a281527140315321ba904350213032105097a184a08481939573927382739173b07390738073a06291527032a2815271502121303210b7939783927382732173437132717031))).map Grid.toRows)
private def box27924_8_gram43_run0 : Option (Grid 12) := box27924_8_gram43_run0Rows.map Grid.ofRows
private theorem box27924_8_gram43_run0_eq : (box27924_8_gram39_right.bind (run row27924Orientation.signs 32 0xa193a3b291a2a182ba62b3528132a281ba21a821a2b6b2a6b175a174928392738273b253a182ba62a28152715321ba90a79021303210b2a6a184a08481938273b0739073b753b253a062915260527032a281527140315321ba904350213032105097a184a08481939573927382739173b07390738073a06291527032a2815271502121303210b7939783927382732173437132717031)) = box27924_8_gram43_run0 := by decide +kernel

private def box27924_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram43_run0.bind (run row27924Orientation.signs 32 0xa193a3b291a2a182ba62b3528132a281ba21a821a2b6b2a6b175a174928392738273b253a182ba62a28152715321ba90a79021303210b2a6a184a08481938273b0739073b753b253a062915260527032a28152714031))).map Grid.toRows)
private def box27924_8_gram43_run32 : Option (Grid 12) := box27924_8_gram43_run32Rows.map Grid.ofRows
private theorem box27924_8_gram43_run32_eq : (box27924_8_gram43_run0.bind (run row27924Orientation.signs 32 0xa193a3b291a2a182ba62b3528132a281ba21a821a2b6b2a6b175a174928392738273b253a182ba62a28152715321ba90a79021303210b2a6a184a08481938273b0739073b753b253a062915260527032a28152714031)) = box27924_8_gram43_run32 := by decide +kernel

private def box27924_8_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram43_run32.bind (run row27924Orientation.signs 11 0xa193a3b291a2a182ba62b3528132a281ba21a821a2b6))).map Grid.toRows)
private def box27924_8_gram43_run64 : Option (Grid 12) := box27924_8_gram43_run64Rows.map Grid.ofRows
private theorem box27924_8_gram43_run64_eq : (box27924_8_gram43_run32.bind (run row27924Orientation.signs 11 0xa193a3b291a2a182ba62b3528132a281ba21a821a2b6)) = box27924_8_gram43_run64 := by decide +kernel

private theorem box27924_8_gram43_run : box27924_8_gram39_right.bind (run row27924Orientation.signs 75 0xa193a3b291a2a182ba62b3528132a281ba21a821a2b6b2a6b175a174928392738273b253a182ba62a28152715321ba90a79021303210b2a6a184a08481938273b0739073b753b253a062915260527032a281527140315321ba904350213032105097a184a08481939573927382739173b07390738073a06291527032a2815271502121303210b7939783927382732173437132717031) = box27924_8_gram43_run64 :=
  run_from_eq row27924Orientation.signs 32 43 0xa193a3b291a2a182ba62b3528132a281ba21a821a2b6b2a6b175a174928392738273b253a182ba62a28152715321ba90a79021303210b2a6a184a08481938273b0739073b753b253a062915260527032a281527140315321ba904350213032105097a184a08481939573927382739173b07390738073a06291527032a2815271502121303210b7939783927382732173437132717031 box27924_8_gram43_run0_eq (run_from_eq row27924Orientation.signs 32 11 0xa193a3b291a2a182ba62b3528132a281ba21a821a2b6b2a6b175a174928392738273b253a182ba62a28152715321ba90a79021303210b2a6a184a08481938273b0739073b753b253a062915260527032a28152714031 box27924_8_gram43_run32_eq (box27924_8_gram43_run64_eq))

def box27924_8_gram43 : Tree 12 := .close 75 0xa193a3b291a2a182ba62b3528132a281ba21a821a2b6b2a6b175a174928392738273b253a182ba62a28152715321ba90a79021303210b2a6a184a08481938273b0739073b753b253a062915260527032a281527140315321ba904350213032105097a184a08481939573927382739173b07390738073a06291527032a2815271502121303210b7939783927382732173437132717031
private theorem box27924_8_gram43_checked : box27924_8_gram43.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram43_run (by decide +kernel)

def box27924_8_gram39 : Tree 12 := .split 12 0x213032109283502121303210213032109175547182713271 3 7 (79914426982719) box27924_8_gram40 box27924_8_gram43
private theorem box27924_8_gram39_checked : box27924_8_gram39.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram39_run box27924_8_gram39_left_eq box27924_8_gram39_right_eq box27924_8_gram40_checked box27924_8_gram43_checked

private def box27924_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram38_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27924_8_gram44_run0 : Option (Grid 12) := box27924_8_gram44_run0Rows.map Grid.ofRows
private theorem box27924_8_gram44_run0_eq : (box27924_8_gram38_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_8_gram44_run0 := by decide +kernel

private theorem box27924_8_gram44_run : box27924_8_gram38_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_8_gram44_run0 :=
  box27924_8_gram44_run0_eq

private def box27924_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram44_run0 0 0 3 7 (79914426982719) false).map Grid.toRows)
private def box27924_8_gram44_left : Option (Grid 12) := box27924_8_gram44_leftRows.map Grid.ofRows
private theorem box27924_8_gram44_left_eq : splitChild? row27924Orientation.signs box27924_8_gram44_run0 0 0 3 7 (79914426982719) false = box27924_8_gram44_left := by decide +kernel

private def box27924_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram44_run0 0 0 3 7 (79914426982719) true).map Grid.toRows)
private def box27924_8_gram44_right : Option (Grid 12) := box27924_8_gram44_rightRows.map Grid.ofRows
private theorem box27924_8_gram44_right_eq : splitChild? row27924Orientation.signs box27924_8_gram44_run0 0 0 3 7 (79914426982719) true = box27924_8_gram44_right := by decide +kernel

private def box27924_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram44_left.bind (run row27924Orientation.signs 6 0x91734375a184978381735371))).map Grid.toRows)
private def box27924_8_gram45_run0 : Option (Grid 12) := box27924_8_gram45_run0Rows.map Grid.ofRows
private theorem box27924_8_gram45_run0_eq : (box27924_8_gram44_left.bind (run row27924Orientation.signs 6 0x91734375a184978381735371)) = box27924_8_gram45_run0 := by decide +kernel

private theorem box27924_8_gram45_run : box27924_8_gram44_left.bind (run row27924Orientation.signs 6 0x91734375a184978381735371) = box27924_8_gram45_run0 :=
  box27924_8_gram45_run0_eq

private def box27924_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram45_run0 0 0 1 7 (-79344389775408) false).map Grid.toRows)
private def box27924_8_gram45_left : Option (Grid 12) := box27924_8_gram45_leftRows.map Grid.ofRows
private theorem box27924_8_gram45_left_eq : splitChild? row27924Orientation.signs box27924_8_gram45_run0 0 0 1 7 (-79344389775408) false = box27924_8_gram45_left := by decide +kernel

private def box27924_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram45_run0 0 0 1 7 (-79344389775408) true).map Grid.toRows)
private def box27924_8_gram45_right : Option (Grid 12) := box27924_8_gram45_rightRows.map Grid.ofRows
private theorem box27924_8_gram45_right_eq : splitChild? row27924Orientation.signs box27924_8_gram45_run0 0 0 1 7 (-79344389775408) true = box27924_8_gram45_right := by decide +kernel

private def box27924_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram45_left.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6a174ba53a352a791a391a281a2b6a574a174b27382732173ba53b753a791a391a78153413270a574a17491738173a7915471437132717031))).map Grid.toRows)
private def box27924_8_gram46_run0 : Option (Grid 12) := box27924_8_gram46_run0Rows.map Grid.ofRows
private theorem box27924_8_gram46_run0_eq : (box27924_8_gram45_left.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6a174ba53a352a791a391a281a2b6a574a174b27382732173ba53b753a791a391a78153413270a574a17491738173a7915471437132717031)) = box27924_8_gram46_run0 := by decide +kernel

private def box27924_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram46_run0.bind (run row27924Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27924_8_gram46_run32 : Option (Grid 12) := box27924_8_gram46_run32Rows.map Grid.ofRows
private theorem box27924_8_gram46_run32_eq : (box27924_8_gram46_run0.bind (run row27924Orientation.signs 1 0x3210)) = box27924_8_gram46_run32 := by decide +kernel

private theorem box27924_8_gram46_run : box27924_8_gram45_left.bind (run row27924Orientation.signs 33 0x321021a832b7a2b6b2a6a174ba53a352a791a391a281a2b6a574a174b27382732173ba53b753a791a391a78153413270a574a17491738173a7915471437132717031) = box27924_8_gram46_run32 :=
  run_from_eq row27924Orientation.signs 32 1 0x321021a832b7a2b6b2a6a174ba53a352a791a391a281a2b6a574a174b27382732173ba53b753a791a391a78153413270a574a17491738173a7915471437132717031 box27924_8_gram46_run0_eq (box27924_8_gram46_run32_eq)

def box27924_8_gram46 : Tree 12 := .close 33 0x321021a832b7a2b6b2a6a174ba53a352a791a391a281a2b6a574a174b27382732173ba53b753a791a391a78153413270a574a17491738173a7915471437132717031
private theorem box27924_8_gram46_checked : box27924_8_gram46.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box27924_8_gram46_run (by decide +kernel)

private def box27924_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram45_right.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6a174a793ba53a352a391a281a2b6a574a174b27382732173ba53b753a352a791a39153413270a574a17491738173a791547143717031))).map Grid.toRows)
private def box27924_8_gram47_run0 : Option (Grid 12) := box27924_8_gram47_run0Rows.map Grid.ofRows
private theorem box27924_8_gram47_run0_eq : (box27924_8_gram45_right.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6a174a793ba53a352a391a281a2b6a574a174b27382732173ba53b753a352a791a39153413270a574a17491738173a791547143717031)) = box27924_8_gram47_run0 := by decide +kernel

private theorem box27924_8_gram47_run : box27924_8_gram45_right.bind (run row27924Orientation.signs 32 0x321021a832b7a2b6b2a6a174a793ba53a352a391a281a2b6a574a174b27382732173ba53b753a352a791a39153413270a574a17491738173a791547143717031) = box27924_8_gram47_run0 :=
  box27924_8_gram47_run0_eq

def box27924_8_gram47 : Tree 12 := .close 32 0x321021a832b7a2b6b2a6a174a793ba53a352a391a281a2b6a574a174b27382732173ba53b753a352a791a39153413270a574a17491738173a791547143717031
private theorem box27924_8_gram47_checked : box27924_8_gram47.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram47_run (by decide +kernel)

def box27924_8_gram45 : Tree 12 := .split 6 0x91734375a184978381735371 1 7 (-79344389775408) box27924_8_gram46 box27924_8_gram47
private theorem box27924_8_gram45_checked : box27924_8_gram45.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box27924_8_gram45_run box27924_8_gram45_left_eq box27924_8_gram45_right_eq box27924_8_gram46_checked box27924_8_gram47_checked

private def box27924_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram44_right.bind (run row27924Orientation.signs 10 0x2130321095739173a04121303210928797833271))).map Grid.toRows)
private def box27924_8_gram48_run0 : Option (Grid 12) := box27924_8_gram48_run0Rows.map Grid.ofRows
private theorem box27924_8_gram48_run0_eq : (box27924_8_gram44_right.bind (run row27924Orientation.signs 10 0x2130321095739173a04121303210928797833271)) = box27924_8_gram48_run0 := by decide +kernel

private theorem box27924_8_gram48_run : box27924_8_gram44_right.bind (run row27924Orientation.signs 10 0x2130321095739173a04121303210928797833271) = box27924_8_gram48_run0 :=
  box27924_8_gram48_run0_eq

private def box27924_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram48_run0 0 0 1 7 (-79344389775408) false).map Grid.toRows)
private def box27924_8_gram48_left : Option (Grid 12) := box27924_8_gram48_leftRows.map Grid.ofRows
private theorem box27924_8_gram48_left_eq : splitChild? row27924Orientation.signs box27924_8_gram48_run0 0 0 1 7 (-79344389775408) false = box27924_8_gram48_left := by decide +kernel

private def box27924_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram48_run0 0 0 1 7 (-79344389775408) true).map Grid.toRows)
private def box27924_8_gram48_right : Option (Grid 12) := box27924_8_gram48_rightRows.map Grid.ofRows
private theorem box27924_8_gram48_right_eq : splitChild? row27924Orientation.signs box27924_8_gram48_run0 0 0 1 7 (-79344389775408) true = box27924_8_gram48_right := by decide +kernel

private def box27924_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram48_left.bind (run row27924Orientation.signs 32 0x321021a93297a2b692b6b2a6ba84b4a39273b253ba43a1b2ba62b132a2815271b82121309620321096baa3b9b397a2b692b6b2a6b475b1758273b25396b260b2ba62b732b132a281527121303210a2b692b6b2a692738273ba53b253ba62a281527121303210b2a6a395a5748273b073b753b253a391a781a28152715341ba9021303210a784a184a08184714371213032104375a184827391738173b07390738073b75354715371827132717031))).map Grid.toRows)
private def box27924_8_gram49_run0 : Option (Grid 12) := box27924_8_gram49_run0Rows.map Grid.ofRows
private theorem box27924_8_gram49_run0_eq : (box27924_8_gram48_left.bind (run row27924Orientation.signs 32 0x321021a93297a2b692b6b2a6ba84b4a39273b253ba43a1b2ba62b132a2815271b82121309620321096baa3b9b397a2b692b6b2a6b475b1758273b25396b260b2ba62b732b132a281527121303210a2b692b6b2a692738273ba53b253ba62a281527121303210b2a6a395a5748273b073b753b253a391a781a28152715341ba9021303210a784a184a08184714371213032104375a184827391738173b07390738073b75354715371827132717031)) = box27924_8_gram49_run0 := by decide +kernel

private def box27924_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram49_run0.bind (run row27924Orientation.signs 32 0x321021a93297a2b692b6b2a6ba84b4a39273b253ba43a1b2ba62b132a2815271b82121309620321096baa3b9b397a2b692b6b2a6b475b1758273b25396b260b2ba62b732b132a281527121303210a2b692b6b2a692738273ba53b253ba62a281527121303210b2a6a395a5748273))).map Grid.toRows)
private def box27924_8_gram49_run32 : Option (Grid 12) := box27924_8_gram49_run32Rows.map Grid.ofRows
private theorem box27924_8_gram49_run32_eq : (box27924_8_gram49_run0.bind (run row27924Orientation.signs 32 0x321021a93297a2b692b6b2a6ba84b4a39273b253ba43a1b2ba62b132a2815271b82121309620321096baa3b9b397a2b692b6b2a6b475b1758273b25396b260b2ba62b732b132a281527121303210a2b692b6b2a692738273ba53b253ba62a281527121303210b2a6a395a5748273)) = box27924_8_gram49_run32 := by decide +kernel

private def box27924_8_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram49_run32.bind (run row27924Orientation.signs 23 0x321021a93297a2b692b6b2a6ba84b4a39273b253ba43a1b2ba62b132a2815271b82121309620321096baa3b9b397))).map Grid.toRows)
private def box27924_8_gram49_run64 : Option (Grid 12) := box27924_8_gram49_run64Rows.map Grid.ofRows
private theorem box27924_8_gram49_run64_eq : (box27924_8_gram49_run32.bind (run row27924Orientation.signs 23 0x321021a93297a2b692b6b2a6ba84b4a39273b253ba43a1b2ba62b132a2815271b82121309620321096baa3b9b397)) = box27924_8_gram49_run64 := by decide +kernel

private theorem box27924_8_gram49_run : box27924_8_gram48_left.bind (run row27924Orientation.signs 87 0x321021a93297a2b692b6b2a6ba84b4a39273b253ba43a1b2ba62b132a2815271b82121309620321096baa3b9b397a2b692b6b2a6b475b1758273b25396b260b2ba62b732b132a281527121303210a2b692b6b2a692738273ba53b253ba62a281527121303210b2a6a395a5748273b073b753b253a391a781a28152715341ba9021303210a784a184a08184714371213032104375a184827391738173b07390738073b75354715371827132717031) = box27924_8_gram49_run64 :=
  run_from_eq row27924Orientation.signs 32 55 0x321021a93297a2b692b6b2a6ba84b4a39273b253ba43a1b2ba62b132a2815271b82121309620321096baa3b9b397a2b692b6b2a6b475b1758273b25396b260b2ba62b732b132a281527121303210a2b692b6b2a692738273ba53b253ba62a281527121303210b2a6a395a5748273b073b753b253a391a781a28152715341ba9021303210a784a184a08184714371213032104375a184827391738173b07390738073b75354715371827132717031 box27924_8_gram49_run0_eq (run_from_eq row27924Orientation.signs 32 23 0x321021a93297a2b692b6b2a6ba84b4a39273b253ba43a1b2ba62b132a2815271b82121309620321096baa3b9b397a2b692b6b2a6b475b1758273b25396b260b2ba62b732b132a281527121303210a2b692b6b2a692738273ba53b253ba62a281527121303210b2a6a395a5748273 box27924_8_gram49_run32_eq (box27924_8_gram49_run64_eq))

def box27924_8_gram49 : Tree 12 := .close 87 0x321021a93297a2b692b6b2a6ba84b4a39273b253ba43a1b2ba62b132a2815271b82121309620321096baa3b9b397a2b692b6b2a6b475b1758273b25396b260b2ba62b732b132a281527121303210a2b692b6b2a692738273ba53b253ba62a281527121303210b2a6a395a5748273b073b753b253a391a781a28152715341ba9021303210a784a184a08184714371213032104375a184827391738173b07390738073b75354715371827132717031
private theorem box27924_8_gram49_checked : box27924_8_gram49.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box27924_8_gram49_run (by decide +kernel)

private def box27924_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram48_right.bind (run row27924Orientation.signs 29 0x92b6b2a6a28121808273ba533210a395a574a7912180a1748273a79153413210a784a184a3918471437143759173817380735471537192717031))).map Grid.toRows)
private def box27924_8_gram50_run0 : Option (Grid 12) := box27924_8_gram50_run0Rows.map Grid.ofRows
private theorem box27924_8_gram50_run0_eq : (box27924_8_gram48_right.bind (run row27924Orientation.signs 29 0x92b6b2a6a28121808273ba533210a395a574a7912180a1748273a79153413210a784a184a3918471437143759173817380735471537192717031)) = box27924_8_gram50_run0 := by decide +kernel

private theorem box27924_8_gram50_run : box27924_8_gram48_right.bind (run row27924Orientation.signs 29 0x92b6b2a6a28121808273ba533210a395a574a7912180a1748273a79153413210a784a184a3918471437143759173817380735471537192717031) = box27924_8_gram50_run0 :=
  box27924_8_gram50_run0_eq

private def box27924_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram50_run0 0 0 3 7 (89528325746823) false).map Grid.toRows)
private def box27924_8_gram50_left : Option (Grid 12) := box27924_8_gram50_leftRows.map Grid.ofRows
private theorem box27924_8_gram50_left_eq : splitChild? row27924Orientation.signs box27924_8_gram50_run0 0 0 3 7 (89528325746823) false = box27924_8_gram50_left := by decide +kernel

private def box27924_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram50_run0 0 0 3 7 (89528325746823) true).map Grid.toRows)
private def box27924_8_gram50_right : Option (Grid 12) := box27924_8_gram50_rightRows.map Grid.ofRows
private theorem box27924_8_gram50_right_eq : splitChild? row27924Orientation.signs box27924_8_gram50_run0 0 0 3 7 (89528325746823) true = box27924_8_gram50_right := by decide +kernel

private def box27924_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram50_left.bind (run row27924Orientation.signs 16 0x321021a932b7b397a2b6b2a6a1849783b273927391738173ba53b75353713270))).map Grid.toRows)
private def box27924_8_gram51_run0 : Option (Grid 12) := box27924_8_gram51_run0Rows.map Grid.ofRows
private theorem box27924_8_gram51_run0_eq : (box27924_8_gram50_left.bind (run row27924Orientation.signs 16 0x321021a932b7b397a2b6b2a6a1849783b273927391738173ba53b75353713270)) = box27924_8_gram51_run0 := by decide +kernel

private theorem box27924_8_gram51_run : box27924_8_gram50_left.bind (run row27924Orientation.signs 16 0x321021a932b7b397a2b6b2a6a1849783b273927391738173ba53b75353713270) = box27924_8_gram51_run0 :=
  box27924_8_gram51_run0_eq

def box27924_8_gram51 : Tree 12 := .close 16 0x321021a932b7b397a2b6b2a6a1849783b273927391738173ba53b75353713270
private theorem box27924_8_gram51_checked : box27924_8_gram51.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box27924_8_gram51_run (by decide +kernel)

private def box27924_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram50_right.bind (run row27924Orientation.signs 21 0x973292a12130321021a93297a2b692a5a18497839573b273927391738173ba53b753a352537132713210))).map Grid.toRows)
private def box27924_8_gram52_run0 : Option (Grid 12) := box27924_8_gram52_run0Rows.map Grid.ofRows
private theorem box27924_8_gram52_run0_eq : (box27924_8_gram50_right.bind (run row27924Orientation.signs 21 0x973292a12130321021a93297a2b692a5a18497839573b273927391738173ba53b753a352537132713210)) = box27924_8_gram52_run0 := by decide +kernel

private theorem box27924_8_gram52_run : box27924_8_gram50_right.bind (run row27924Orientation.signs 21 0x973292a12130321021a93297a2b692a5a18497839573b273927391738173ba53b753a352537132713210) = box27924_8_gram52_run0 :=
  box27924_8_gram52_run0_eq

def box27924_8_gram52 : Tree 12 := .close 21 0x973292a12130321021a93297a2b692a5a18497839573b273927391738173ba53b753a352537132713210
private theorem box27924_8_gram52_checked : box27924_8_gram52.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram52_run (by decide +kernel)

def box27924_8_gram50 : Tree 12 := .split 29 0x92b6b2a6a28121808273ba533210a395a574a7912180a1748273a79153413210a784a184a3918471437143759173817380735471537192717031 3 7 (89528325746823) box27924_8_gram51 box27924_8_gram52
private theorem box27924_8_gram50_checked : box27924_8_gram50.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box27924_8_gram50_run box27924_8_gram50_left_eq box27924_8_gram50_right_eq box27924_8_gram51_checked box27924_8_gram52_checked

def box27924_8_gram48 : Tree 12 := .split 10 0x2130321095739173a04121303210928797833271 1 7 (-79344389775408) box27924_8_gram49 box27924_8_gram50
private theorem box27924_8_gram48_checked : box27924_8_gram48.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box27924_8_gram48_run box27924_8_gram48_left_eq box27924_8_gram48_right_eq box27924_8_gram49_checked box27924_8_gram50_checked

def box27924_8_gram44 : Tree 12 := .split 1 0x5471 3 7 (79914426982719) box27924_8_gram45 box27924_8_gram48
private theorem box27924_8_gram44_checked : box27924_8_gram44.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box27924_8_gram44_run box27924_8_gram44_left_eq box27924_8_gram44_right_eq box27924_8_gram45_checked box27924_8_gram48_checked

def box27924_8_gram38 : Tree 12 := .split 1 0x9783 1 7 (-90767060850871) box27924_8_gram39 box27924_8_gram44
theorem box27924_8_gram38_checked : box27924_8_gram38.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box27924_8_gram38_run box27924_8_gram38_left_eq box27924_8_gram38_right_eq box27924_8_gram39_checked box27924_8_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
