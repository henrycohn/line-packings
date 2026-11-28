module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

/-! # Gram checks for row 27919 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27919_12_gram93_run : box27919_12_gram77_right.bind (run row27919Orientation.signs 0 0x0) = box27919_12_gram77_right :=
  run_from_zero row27919Orientation.signs 0 box27919_12_gram77_right

private def box27919_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram77_right 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27919_12_gram93_left : Option (Grid 12) := box27919_12_gram93_leftRows.map Grid.ofRows
private theorem box27919_12_gram93_left_eq : splitChild? row27919Orientation.signs box27919_12_gram77_right 0 0 1 7 (-81929460027095) false = box27919_12_gram93_left := by decide +kernel

private def box27919_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram77_right 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27919_12_gram93_right : Option (Grid 12) := box27919_12_gram93_rightRows.map Grid.ofRows
private theorem box27919_12_gram93_right_eq : splitChild? row27919Orientation.signs box27919_12_gram77_right 0 0 1 7 (-81929460027095) true = box27919_12_gram93_right := by decide +kernel

private def box27919_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram93_left.bind (run row27919Orientation.signs 6 0x987090738073975353717031))).map Grid.toRows)
private def box27919_12_gram94_run0 : Option (Grid 12) := box27919_12_gram94_run0Rows.map Grid.ofRows
private theorem box27919_12_gram94_run0_eq : (box27919_12_gram93_left.bind (run row27919Orientation.signs 6 0x987090738073975353717031)) = box27919_12_gram94_run0 := by decide +kernel

private theorem box27919_12_gram94_run : box27919_12_gram93_left.bind (run row27919Orientation.signs 6 0x987090738073975353717031) = box27919_12_gram94_run0 :=
  box27919_12_gram94_run0_eq

private def box27919_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram94_run0 0 0 3 7 (66147721490306) false).map Grid.toRows)
private def box27919_12_gram94_left : Option (Grid 12) := box27919_12_gram94_leftRows.map Grid.ofRows
private theorem box27919_12_gram94_left_eq : splitChild? row27919Orientation.signs box27919_12_gram94_run0 0 0 3 7 (66147721490306) false = box27919_12_gram94_left := by decide +kernel

private def box27919_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram94_run0 0 0 3 7 (66147721490306) true).map Grid.toRows)
private def box27919_12_gram94_right : Option (Grid 12) := box27919_12_gram94_rightRows.map Grid.ofRows
private theorem box27919_12_gram94_right_eq : splitChild? row27919Orientation.signs box27919_12_gram94_run0 0 0 3 7 (66147721490306) true = box27919_12_gram94_right := by decide +kernel

private def box27919_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram94_left.bind (run row27919Orientation.signs 7 0x6152423140318173217343713270))).map Grid.toRows)
private def box27919_12_gram95_run0 : Option (Grid 12) := box27919_12_gram95_run0Rows.map Grid.ofRows
private theorem box27919_12_gram95_run0_eq : (box27919_12_gram94_left.bind (run row27919Orientation.signs 7 0x6152423140318173217343713270)) = box27919_12_gram95_run0 := by decide +kernel

private theorem box27919_12_gram95_run : box27919_12_gram94_left.bind (run row27919Orientation.signs 7 0x6152423140318173217343713270) = box27919_12_gram95_run0 :=
  box27919_12_gram95_run0_eq

private def box27919_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram95_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27919_12_gram95_left : Option (Grid 12) := box27919_12_gram95_leftRows.map Grid.ofRows
private theorem box27919_12_gram95_left_eq : splitChild? row27919Orientation.signs box27919_12_gram95_run0 0 0 1 7 (-87463589881359) false = box27919_12_gram95_left := by decide +kernel

private def box27919_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram95_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27919_12_gram95_right : Option (Grid 12) := box27919_12_gram95_rightRows.map Grid.ofRows
private theorem box27919_12_gram95_right_eq : splitChild? row27919Orientation.signs box27919_12_gram95_run0 0 0 1 7 (-87463589881359) true = box27919_12_gram95_right := by decide +kernel

private def box27919_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram95_left.bind (run row27919Orientation.signs 27 0xa354a593a352a395a295a574a793a5939253a352a574a274a7915341427032705287a194857391739753945354715371437182717031))).map Grid.toRows)
private def box27919_12_gram96_run0 : Option (Grid 12) := box27919_12_gram96_run0Rows.map Grid.ofRows
private theorem box27919_12_gram96_run0_eq : (box27919_12_gram95_left.bind (run row27919Orientation.signs 27 0xa354a593a352a395a295a574a793a5939253a352a574a274a7915341427032705287a194857391739753945354715371437182717031)) = box27919_12_gram96_run0 := by decide +kernel

private theorem box27919_12_gram96_run : box27919_12_gram95_left.bind (run row27919Orientation.signs 27 0xa354a593a352a395a295a574a793a5939253a352a574a274a7915341427032705287a194857391739753945354715371437182717031) = box27919_12_gram96_run0 :=
  box27919_12_gram96_run0_eq

def box27919_12_gram96 : Tree 12 := .close 27 0xa354a593a352a395a295a574a793a5939253a352a574a274a7915341427032705287a194857391739753945354715371437182717031
private theorem box27919_12_gram96_checked : box27919_12_gram96.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram95_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram96_run (by decide +kernel)

private def box27919_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram95_right.bind (run row27919Orientation.signs 32 0x207552a470a450a4a274a074a754a593a753a543a062a352423160b9a395a295b084a574a793a593967392536372a3527632a291427063b9b475b375a574a274a17490835273917321735073975392536372a7919681768184715341403142703270b387b785a19461849873857352739173817380739753945384715471537143717031))).map Grid.toRows)
private def box27919_12_gram97_run0 : Option (Grid 12) := box27919_12_gram97_run0Rows.map Grid.ofRows
private theorem box27919_12_gram97_run0_eq : (box27919_12_gram95_right.bind (run row27919Orientation.signs 32 0x207552a470a450a4a274a074a754a593a753a543a062a352423160b9a395a295b084a574a793a593967392536372a3527632a291427063b9b475b375a574a274a17490835273917321735073975392536372a7919681768184715341403142703270b387b785a19461849873857352739173817380739753945384715471537143717031)) = box27919_12_gram97_run0 := by decide +kernel

private def box27919_12_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram97_run0.bind (run row27919Orientation.signs 32 0x207552a470a450a4a274a074a754a593a753a543a062a352423160b9a395a295b084a574a793a593967392536372a3527632a291427063b9b475b375a574a274a1749083))).map Grid.toRows)
private def box27919_12_gram97_run32 : Option (Grid 12) := box27919_12_gram97_run32Rows.map Grid.ofRows
private theorem box27919_12_gram97_run32_eq : (box27919_12_gram97_run0.bind (run row27919Orientation.signs 32 0x207552a470a450a4a274a074a754a593a753a543a062a352423160b9a395a295b084a574a793a593967392536372a3527632a291427063b9b475b375a574a274a1749083)) = box27919_12_gram97_run32 := by decide +kernel

private def box27919_12_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram97_run32.bind (run row27919Orientation.signs 2 0x207552a4))).map Grid.toRows)
private def box27919_12_gram97_run64 : Option (Grid 12) := box27919_12_gram97_run64Rows.map Grid.ofRows
private theorem box27919_12_gram97_run64_eq : (box27919_12_gram97_run32.bind (run row27919Orientation.signs 2 0x207552a4)) = box27919_12_gram97_run64 := by decide +kernel

private theorem box27919_12_gram97_run : box27919_12_gram95_right.bind (run row27919Orientation.signs 66 0x207552a470a450a4a274a074a754a593a753a543a062a352423160b9a395a295b084a574a793a593967392536372a3527632a291427063b9b475b375a574a274a17490835273917321735073975392536372a7919681768184715341403142703270b387b785a19461849873857352739173817380739753945384715471537143717031) = box27919_12_gram97_run64 :=
  run_from_eq row27919Orientation.signs 32 34 0x207552a470a450a4a274a074a754a593a753a543a062a352423160b9a395a295b084a574a793a593967392536372a3527632a291427063b9b475b375a574a274a17490835273917321735073975392536372a7919681768184715341403142703270b387b785a19461849873857352739173817380739753945384715471537143717031 box27919_12_gram97_run0_eq (run_from_eq row27919Orientation.signs 32 2 0x207552a470a450a4a274a074a754a593a753a543a062a352423160b9a395a295b084a574a793a593967392536372a3527632a291427063b9b475b375a574a274a1749083 box27919_12_gram97_run32_eq (box27919_12_gram97_run64_eq))

def box27919_12_gram97 : Tree 12 := .close 66 0x207552a470a450a4a274a074a754a593a753a543a062a352423160b9a395a295b084a574a793a593967392536372a3527632a291427063b9b475b375a574a274a17490835273917321735073975392536372a7919681768184715341403142703270b387b785a19461849873857352739173817380739753945384715471537143717031
private theorem box27919_12_gram97_checked : box27919_12_gram97.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram95_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram97_run (by decide +kernel)

def box27919_12_gram95 : Tree 12 := .split 7 0x6152423140318173217343713270 1 7 (-87463589881359) box27919_12_gram96 box27919_12_gram97
private theorem box27919_12_gram95_checked : box27919_12_gram95.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram94_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram95_run box27919_12_gram95_left_eq box27919_12_gram95_right_eq box27919_12_gram96_checked box27919_12_gram97_checked

private def box27919_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram94_right.bind (run row27919Orientation.signs 7 0x4231403121309783437132713270))).map Grid.toRows)
private def box27919_12_gram98_run0 : Option (Grid 12) := box27919_12_gram98_run0Rows.map Grid.ofRows
private theorem box27919_12_gram98_run0_eq : (box27919_12_gram94_right.bind (run row27919Orientation.signs 7 0x4231403121309783437132713270)) = box27919_12_gram98_run0 := by decide +kernel

private theorem box27919_12_gram98_run : box27919_12_gram94_right.bind (run row27919Orientation.signs 7 0x4231403121309783437132713270) = box27919_12_gram98_run0 :=
  box27919_12_gram98_run0_eq

private def box27919_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram98_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27919_12_gram98_left : Option (Grid 12) := box27919_12_gram98_leftRows.map Grid.ofRows
private theorem box27919_12_gram98_left_eq : splitChild? row27919Orientation.signs box27919_12_gram98_run0 0 0 1 7 (-87463589881359) false = box27919_12_gram98_left := by decide +kernel

private def box27919_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram98_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27919_12_gram98_right : Option (Grid 12) := box27919_12_gram98_rightRows.map Grid.ofRows
private theorem box27919_12_gram98_right_eq : splitChild? row27919Orientation.signs box27919_12_gram98_run0 0 0 1 7 (-87463589881359) true = box27919_12_gram98_right := by decide +kernel

private def box27919_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram98_left.bind (run row27919Orientation.signs 32 0x21a5217552a4a574a274a174a754a593a753a543a352a395a295a574a793a593a352a391a295a174a5939253a543a352a791a291427121305287a574a274a17485738273a7915341927042703270a1949173975394539253547153714371827132717031))).map Grid.toRows)
private def box27919_12_gram99_run0 : Option (Grid 12) := box27919_12_gram99_run0Rows.map Grid.ofRows
private theorem box27919_12_gram99_run0_eq : (box27919_12_gram98_left.bind (run row27919Orientation.signs 32 0x21a5217552a4a574a274a174a754a593a753a543a352a395a295a574a793a593a352a391a295a174a5939253a543a352a791a291427121305287a574a274a17485738273a7915341927042703270a1949173975394539253547153714371827132717031)) = box27919_12_gram99_run0 := by decide +kernel

private def box27919_12_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram99_run0.bind (run row27919Orientation.signs 18 0x21a5217552a4a574a274a174a754a593a753a543a352a395a295a574a793a593a352a391))).map Grid.toRows)
private def box27919_12_gram99_run32 : Option (Grid 12) := box27919_12_gram99_run32Rows.map Grid.ofRows
private theorem box27919_12_gram99_run32_eq : (box27919_12_gram99_run0.bind (run row27919Orientation.signs 18 0x21a5217552a4a574a274a174a754a593a753a543a352a395a295a574a793a593a352a391)) = box27919_12_gram99_run32 := by decide +kernel

private theorem box27919_12_gram99_run : box27919_12_gram98_left.bind (run row27919Orientation.signs 50 0x21a5217552a4a574a274a174a754a593a753a543a352a395a295a574a793a593a352a391a295a174a5939253a543a352a791a291427121305287a574a274a17485738273a7915341927042703270a1949173975394539253547153714371827132717031) = box27919_12_gram99_run32 :=
  run_from_eq row27919Orientation.signs 32 18 0x21a5217552a4a574a274a174a754a593a753a543a352a395a295a574a793a593a352a391a295a174a5939253a543a352a791a291427121305287a574a274a17485738273a7915341927042703270a1949173975394539253547153714371827132717031 box27919_12_gram99_run0_eq (box27919_12_gram99_run32_eq)

def box27919_12_gram99 : Tree 12 := .close 50 0x21a5217552a4a574a274a174a754a593a753a543a352a395a295a574a793a593a352a391a295a174a5939253a543a352a791a291427121305287a574a274a17485738273a7915341927042703270a1949173975394539253547153714371827132717031
private theorem box27919_12_gram99_checked : box27919_12_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram98_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram99_run (by decide +kernel)

private def box27919_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram98_right.bind (run row27919Orientation.signs 32 0xa1929172a13291323271a251213092a532a5a395a574a174a793a593a753a543a352a395a295a574a793a5939253a352a291a574a274a174527321739253a791534142703270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_12_gram100_run0 : Option (Grid 12) := box27919_12_gram100_run0Rows.map Grid.ofRows
private theorem box27919_12_gram100_run0_eq : (box27919_12_gram98_right.bind (run row27919Orientation.signs 32 0xa1929172a13291323271a251213092a532a5a395a574a174a793a593a753a543a352a395a295a574a793a5939253a352a291a574a274a174527321739253a791534142703270a1949173975394535471537143717031)) = box27919_12_gram100_run0 := by decide +kernel

private def box27919_12_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram100_run0.bind (run row27919Orientation.signs 11 0xa1929172a13291323271a251213092a532a5a395a574))).map Grid.toRows)
private def box27919_12_gram100_run32 : Option (Grid 12) := box27919_12_gram100_run32Rows.map Grid.ofRows
private theorem box27919_12_gram100_run32_eq : (box27919_12_gram100_run0.bind (run row27919Orientation.signs 11 0xa1929172a13291323271a251213092a532a5a395a574)) = box27919_12_gram100_run32 := by decide +kernel

private theorem box27919_12_gram100_run : box27919_12_gram98_right.bind (run row27919Orientation.signs 43 0xa1929172a13291323271a251213092a532a5a395a574a174a793a593a753a543a352a395a295a574a793a5939253a352a291a574a274a174527321739253a791534142703270a1949173975394535471537143717031) = box27919_12_gram100_run32 :=
  run_from_eq row27919Orientation.signs 32 11 0xa1929172a13291323271a251213092a532a5a395a574a174a793a593a753a543a352a395a295a574a793a5939253a352a291a574a274a174527321739253a791534142703270a1949173975394535471537143717031 box27919_12_gram100_run0_eq (box27919_12_gram100_run32_eq)

def box27919_12_gram100 : Tree 12 := .close 43 0xa1929172a13291323271a251213092a532a5a395a574a174a793a593a753a543a352a395a295a574a793a5939253a352a291a574a274a174527321739253a791534142703270a1949173975394535471537143717031
private theorem box27919_12_gram100_checked : box27919_12_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram100_run (by decide +kernel)

def box27919_12_gram98 : Tree 12 := .split 7 0x4231403121309783437132713270 1 7 (-87463589881359) box27919_12_gram99 box27919_12_gram100
private theorem box27919_12_gram98_checked : box27919_12_gram98.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram94_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram98_run box27919_12_gram98_left_eq box27919_12_gram98_right_eq box27919_12_gram99_checked box27919_12_gram100_checked

def box27919_12_gram94 : Tree 12 := .split 6 0x987090738073975353717031 3 7 (66147721490306) box27919_12_gram95 box27919_12_gram98
private theorem box27919_12_gram94_checked : box27919_12_gram94.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram93_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram94_run box27919_12_gram94_left_eq box27919_12_gram94_right_eq box27919_12_gram95_checked box27919_12_gram98_checked

private def box27919_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram93_right.bind (run row27919Orientation.signs 5 0x98719173817397535371))).map Grid.toRows)
private def box27919_12_gram101_run0 : Option (Grid 12) := box27919_12_gram101_run0Rows.map Grid.ofRows
private theorem box27919_12_gram101_run0_eq : (box27919_12_gram93_right.bind (run row27919Orientation.signs 5 0x98719173817397535371)) = box27919_12_gram101_run0 := by decide +kernel

private theorem box27919_12_gram101_run : box27919_12_gram93_right.bind (run row27919Orientation.signs 5 0x98719173817397535371) = box27919_12_gram101_run0 :=
  box27919_12_gram101_run0_eq

private def box27919_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram101_run0 0 0 3 7 (66147721490306) false).map Grid.toRows)
private def box27919_12_gram101_left : Option (Grid 12) := box27919_12_gram101_leftRows.map Grid.ofRows
private theorem box27919_12_gram101_left_eq : splitChild? row27919Orientation.signs box27919_12_gram101_run0 0 0 3 7 (66147721490306) false = box27919_12_gram101_left := by decide +kernel

private def box27919_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram101_run0 0 0 3 7 (66147721490306) true).map Grid.toRows)
private def box27919_12_gram101_right : Option (Grid 12) := box27919_12_gram101_rightRows.map Grid.ofRows
private theorem box27919_12_gram101_right_eq : splitChild? row27919Orientation.signs box27919_12_gram101_run0 0 0 3 7 (66147721490306) true = box27919_12_gram101_right := by decide +kernel

private def box27919_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram101_left.bind (run row27919Orientation.signs 14 0xb3759681b78561849873857391739753615284715341327043717031))).map Grid.toRows)
private def box27919_12_gram102_run0 : Option (Grid 12) := box27919_12_gram102_run0Rows.map Grid.ofRows
private theorem box27919_12_gram102_run0_eq : (box27919_12_gram101_left.bind (run row27919Orientation.signs 14 0xb3759681b78561849873857391739753615284715341327043717031)) = box27919_12_gram102_run0 := by decide +kernel

private theorem box27919_12_gram102_run : box27919_12_gram101_left.bind (run row27919Orientation.signs 14 0xb3759681b78561849873857391739753615284715341327043717031) = box27919_12_gram102_run0 :=
  box27919_12_gram102_run0_eq

private def box27919_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram102_run0 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27919_12_gram102_left : Option (Grid 12) := box27919_12_gram102_leftRows.map Grid.ofRows
private theorem box27919_12_gram102_left_eq : splitChild? row27919Orientation.signs box27919_12_gram102_run0 0 0 1 7 (-76395330172831) false = box27919_12_gram102_left := by decide +kernel

private def box27919_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram102_run0 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27919_12_gram102_right : Option (Grid 12) := box27919_12_gram102_rightRows.map Grid.ofRows
private theorem box27919_12_gram102_right_eq : splitChild? row27919Orientation.signs box27919_12_gram102_run0 0 0 1 7 (-76395330172831) true = box27919_12_gram102_right := by decide +kernel

private def box27919_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram102_left.bind (run row27919Orientation.signs 32 0x207552a470a450a4a574a274a754a593a072a3524231a790a740a54032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a174a793a3529670b475a574a2539253a543a3527632a791427063b96097a194a5749083967352739173217350739753945363727632a7917681534142314031327063b961b8b3875087b785b175a1948573917381732173807397539453637260725471537143717031))).map Grid.toRows)
private def box27919_12_gram103_run0 : Option (Grid 12) := box27919_12_gram103_run0Rows.map Grid.ofRows
private theorem box27919_12_gram103_run0_eq : (box27919_12_gram102_left.bind (run row27919Orientation.signs 32 0x207552a470a450a4a574a274a754a593a072a3524231a790a740a54032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a174a793a3529670b475a574a2539253a543a3527632a791427063b96097a194a5749083967352739173217350739753945363727632a7917681534142314031327063b961b8b3875087b785b175a1948573917381732173807397539453637260725471537143717031)) = box27919_12_gram103_run0 := by decide +kernel

private def box27919_12_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram103_run0.bind (run row27919Orientation.signs 32 0x207552a470a450a4a574a274a754a593a072a3524231a790a740a54032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a174a793a3529670b475a574a2539253a543a3527632a791427063b96097a194a5749083967352739173))).map Grid.toRows)
private def box27919_12_gram103_run32 : Option (Grid 12) := box27919_12_gram103_run32Rows.map Grid.ofRows
private theorem box27919_12_gram103_run32_eq : (box27919_12_gram103_run0.bind (run row27919Orientation.signs 32 0x207552a470a450a4a574a274a754a593a072a3524231a790a740a54032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a174a793a3529670b475a574a2539253a543a3527632a791427063b96097a194a5749083967352739173)) = box27919_12_gram103_run32 := by decide +kernel

private def box27919_12_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram103_run32.bind (run row27919Orientation.signs 18 0x207552a470a450a4a574a274a754a593a072a3524231a790a740a54032a5a395a295a095))).map Grid.toRows)
private def box27919_12_gram103_run64 : Option (Grid 12) := box27919_12_gram103_run64Rows.map Grid.ofRows
private theorem box27919_12_gram103_run64_eq : (box27919_12_gram103_run32.bind (run row27919Orientation.signs 18 0x207552a470a450a4a574a274a754a593a072a3524231a790a740a54032a5a395a295a095)) = box27919_12_gram103_run64 := by decide +kernel

private theorem box27919_12_gram103_run : box27919_12_gram102_left.bind (run row27919Orientation.signs 82 0x207552a470a450a4a574a274a754a593a072a3524231a790a740a54032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a174a793a3529670b475a574a2539253a543a3527632a791427063b96097a194a5749083967352739173217350739753945363727632a7917681534142314031327063b961b8b3875087b785b175a1948573917381732173807397539453637260725471537143717031) = box27919_12_gram103_run64 :=
  run_from_eq row27919Orientation.signs 32 50 0x207552a470a450a4a574a274a754a593a072a3524231a790a740a54032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a174a793a3529670b475a574a2539253a543a3527632a791427063b96097a194a5749083967352739173217350739753945363727632a7917681534142314031327063b961b8b3875087b785b175a1948573917381732173807397539453637260725471537143717031 box27919_12_gram103_run0_eq (run_from_eq row27919Orientation.signs 32 18 0x207552a470a450a4a574a274a754a593a072a3524231a790a740a54032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a174a793a3529670b475a574a2539253a543a3527632a791427063b96097a194a5749083967352739173 box27919_12_gram103_run32_eq (box27919_12_gram103_run64_eq))

def box27919_12_gram103 : Tree 12 := .close 82 0x207552a470a450a4a574a274a754a593a072a3524231a790a740a54032a5a395a295a095a574a793a593a062a352a29160b992a6b084a574a274a174a793a3529670b475a574a2539253a543a3527632a791427063b96097a194a5749083967352739173217350739753945363727632a7917681534142314031327063b961b8b3875087b785b175a1948573917381732173807397539453637260725471537143717031
private theorem box27919_12_gram103_checked : box27919_12_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram102_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram103_run (by decide +kernel)

private def box27919_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram102_right.bind (run row27919Orientation.signs 29 0x32a5a395a574a754a793a593a753a253a543a352a395a574a793a593a253a352a5745273a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_12_gram104_run0 : Option (Grid 12) := box27919_12_gram104_run0Rows.map Grid.ofRows
private theorem box27919_12_gram104_run0_eq : (box27919_12_gram102_right.bind (run row27919Orientation.signs 29 0x32a5a395a574a754a793a593a753a253a543a352a395a574a793a593a253a352a5745273a79153413270a1949173975394535471537143717031)) = box27919_12_gram104_run0 := by decide +kernel

private theorem box27919_12_gram104_run : box27919_12_gram102_right.bind (run row27919Orientation.signs 29 0x32a5a395a574a754a793a593a753a253a543a352a395a574a793a593a253a352a5745273a79153413270a1949173975394535471537143717031) = box27919_12_gram104_run0 :=
  box27919_12_gram104_run0_eq

def box27919_12_gram104 : Tree 12 := .close 29 0x32a5a395a574a754a793a593a753a253a543a352a395a574a793a593a253a352a5745273a79153413270a1949173975394535471537143717031
private theorem box27919_12_gram104_checked : box27919_12_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram102_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram104_run (by decide +kernel)

def box27919_12_gram102 : Tree 12 := .split 14 0xb3759681b78561849873857391739753615284715341327043717031 1 7 (-76395330172831) box27919_12_gram103 box27919_12_gram104
private theorem box27919_12_gram102_checked : box27919_12_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram101_left = true :=
  Tree.checkToFrom_split_eq box27919_12_gram102_run box27919_12_gram102_left_eq box27919_12_gram102_right_eq box27919_12_gram103_checked box27919_12_gram104_checked

private def box27919_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram101_right.bind (run row27919Orientation.signs 4 0x8273327097837031))).map Grid.toRows)
private def box27919_12_gram105_run0 : Option (Grid 12) := box27919_12_gram105_run0Rows.map Grid.ofRows
private theorem box27919_12_gram105_run0_eq : (box27919_12_gram101_right.bind (run row27919Orientation.signs 4 0x8273327097837031)) = box27919_12_gram105_run0 := by decide +kernel

private theorem box27919_12_gram105_run : box27919_12_gram101_right.bind (run row27919Orientation.signs 4 0x8273327097837031) = box27919_12_gram105_run0 :=
  box27919_12_gram105_run0_eq

private def box27919_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram105_run0 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27919_12_gram105_left : Option (Grid 12) := box27919_12_gram105_leftRows.map Grid.ofRows
private theorem box27919_12_gram105_left_eq : splitChild? row27919Orientation.signs box27919_12_gram105_run0 0 0 1 7 (-76395330172831) false = box27919_12_gram105_left := by decide +kernel

private def box27919_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram105_run0 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27919_12_gram105_right : Option (Grid 12) := box27919_12_gram105_rightRows.map Grid.ofRows
private theorem box27919_12_gram105_right_eq : splitChild? row27919Orientation.signs box27919_12_gram105_run0 0 0 1 7 (-76395330172831) true = box27919_12_gram105_right := by decide +kernel

private def box27919_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram105_left.bind (run row27919Orientation.signs 32 0xa354a593a352a281a571a821a721213032a5a395a574a174a893a793a593a753a253a543a352a395a295a574a274a793a593a352a291a574a174a2539253a543a352a791a574a174827352732173a791423121803270a19491738173807397539453547153714371827132717031))).map Grid.toRows)
private def box27919_12_gram106_run0 : Option (Grid 12) := box27919_12_gram106_run0Rows.map Grid.ofRows
private theorem box27919_12_gram106_run0_eq : (box27919_12_gram105_left.bind (run row27919Orientation.signs 32 0xa354a593a352a281a571a821a721213032a5a395a574a174a893a793a593a753a253a543a352a395a295a574a274a793a593a352a291a574a174a2539253a543a352a791a574a174827352732173a791423121803270a19491738173807397539453547153714371827132717031)) = box27919_12_gram106_run0 := by decide +kernel

private def box27919_12_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram106_run0.bind (run row27919Orientation.signs 23 0xa354a593a352a281a571a821a721213032a5a395a574a174a893a793a593a753a253a543a352a395a295a574a274))).map Grid.toRows)
private def box27919_12_gram106_run32 : Option (Grid 12) := box27919_12_gram106_run32Rows.map Grid.ofRows
private theorem box27919_12_gram106_run32_eq : (box27919_12_gram106_run0.bind (run row27919Orientation.signs 23 0xa354a593a352a281a571a821a721213032a5a395a574a174a893a793a593a753a253a543a352a395a295a574a274)) = box27919_12_gram106_run32 := by decide +kernel

private theorem box27919_12_gram106_run : box27919_12_gram105_left.bind (run row27919Orientation.signs 55 0xa354a593a352a281a571a821a721213032a5a395a574a174a893a793a593a753a253a543a352a395a295a574a274a793a593a352a291a574a174a2539253a543a352a791a574a174827352732173a791423121803270a19491738173807397539453547153714371827132717031) = box27919_12_gram106_run32 :=
  run_from_eq row27919Orientation.signs 32 23 0xa354a593a352a281a571a821a721213032a5a395a574a174a893a793a593a753a253a543a352a395a295a574a274a793a593a352a291a574a174a2539253a543a352a791a574a174827352732173a791423121803270a19491738173807397539453547153714371827132717031 box27919_12_gram106_run0_eq (box27919_12_gram106_run32_eq)

def box27919_12_gram106 : Tree 12 := .close 55 0xa354a593a352a281a571a821a721213032a5a395a574a174a893a793a593a753a253a543a352a395a295a574a274a793a593a352a291a574a174a2539253a543a352a791a574a174827352732173a791423121803270a19491738173807397539453547153714371827132717031
private theorem box27919_12_gram106_checked : box27919_12_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram105_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram106_run (by decide +kernel)

private def box27919_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram105_right.bind (run row27919Orientation.signs 32 0x32a5a395a574a793a593a753a253a543a352a395a295a574a274a793a5939253a352a5745273a7915341423121803270a19491738073975394535471537143717031))).map Grid.toRows)
private def box27919_12_gram107_run0 : Option (Grid 12) := box27919_12_gram107_run0Rows.map Grid.ofRows
private theorem box27919_12_gram107_run0_eq : (box27919_12_gram105_right.bind (run row27919Orientation.signs 32 0x32a5a395a574a793a593a753a253a543a352a395a295a574a274a793a5939253a352a5745273a7915341423121803270a19491738073975394535471537143717031)) = box27919_12_gram107_run0 := by decide +kernel

private def box27919_12_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram107_run0.bind (run row27919Orientation.signs 1 0x32a5))).map Grid.toRows)
private def box27919_12_gram107_run32 : Option (Grid 12) := box27919_12_gram107_run32Rows.map Grid.ofRows
private theorem box27919_12_gram107_run32_eq : (box27919_12_gram107_run0.bind (run row27919Orientation.signs 1 0x32a5)) = box27919_12_gram107_run32 := by decide +kernel

private theorem box27919_12_gram107_run : box27919_12_gram105_right.bind (run row27919Orientation.signs 33 0x32a5a395a574a793a593a753a253a543a352a395a295a574a274a793a5939253a352a5745273a7915341423121803270a19491738073975394535471537143717031) = box27919_12_gram107_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x32a5a395a574a793a593a753a253a543a352a395a295a574a274a793a5939253a352a5745273a7915341423121803270a19491738073975394535471537143717031 box27919_12_gram107_run0_eq (box27919_12_gram107_run32_eq)

def box27919_12_gram107 : Tree 12 := .close 33 0x32a5a395a574a793a593a753a253a543a352a395a295a574a274a793a5939253a352a5745273a7915341423121803270a19491738073975394535471537143717031
private theorem box27919_12_gram107_checked : box27919_12_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram105_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram107_run (by decide +kernel)

def box27919_12_gram105 : Tree 12 := .split 4 0x8273327097837031 1 7 (-76395330172831) box27919_12_gram106 box27919_12_gram107
private theorem box27919_12_gram105_checked : box27919_12_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram101_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram105_run box27919_12_gram105_left_eq box27919_12_gram105_right_eq box27919_12_gram106_checked box27919_12_gram107_checked

def box27919_12_gram101 : Tree 12 := .split 5 0x98719173817397535371 3 7 (66147721490306) box27919_12_gram102 box27919_12_gram105
private theorem box27919_12_gram101_checked : box27919_12_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram93_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram101_run box27919_12_gram101_left_eq box27919_12_gram101_right_eq box27919_12_gram102_checked box27919_12_gram105_checked

def box27919_12_gram93 : Tree 12 := .split 0 0x0 1 7 (-81929460027095) box27919_12_gram94 box27919_12_gram101
theorem box27919_12_gram93_checked : box27919_12_gram93.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram77_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram93_run box27919_12_gram93_left_eq box27919_12_gram93_right_eq box27919_12_gram94_checked box27919_12_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
