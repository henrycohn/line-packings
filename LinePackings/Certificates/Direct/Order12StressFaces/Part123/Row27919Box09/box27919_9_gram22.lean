module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box09.Bounds

/-! # Gram checks for row 27919 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram21_left.bind (run row27919Orientation.signs 2 0x43759783))).map Grid.toRows)
private def box27919_9_gram22_run0 : Option (Grid 12) := box27919_9_gram22_run0Rows.map Grid.ofRows
private theorem box27919_9_gram22_run0_eq : (box27919_9_gram21_left.bind (run row27919Orientation.signs 2 0x43759783)) = box27919_9_gram22_run0 := by decide +kernel

private theorem box27919_9_gram22_run : box27919_9_gram21_left.bind (run row27919Orientation.signs 2 0x43759783) = box27919_9_gram22_run0 :=
  box27919_9_gram22_run0_eq

private def box27919_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram22_run0 0 0 1 7 (-91983619744444) false).map Grid.toRows)
private def box27919_9_gram22_left : Option (Grid 12) := box27919_9_gram22_leftRows.map Grid.ofRows
private theorem box27919_9_gram22_left_eq : splitChild? row27919Orientation.signs box27919_9_gram22_run0 0 0 1 7 (-91983619744444) false = box27919_9_gram22_left := by decide +kernel

private def box27919_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram22_run0 0 0 1 7 (-91983619744444) true).map Grid.toRows)
private def box27919_9_gram22_right : Option (Grid 12) := box27919_9_gram22_rightRows.map Grid.ofRows
private theorem box27919_9_gram22_right_eq : splitChild? row27919Orientation.signs box27919_9_gram22_run0 0 0 1 7 (-91983619744444) true = box27919_9_gram22_right := by decide +kernel

private def box27919_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram22_left.bind (run row27919Orientation.signs 3 0x947597535471))).map Grid.toRows)
private def box27919_9_gram23_run0 : Option (Grid 12) := box27919_9_gram23_run0Rows.map Grid.ofRows
private theorem box27919_9_gram23_run0_eq : (box27919_9_gram22_left.bind (run row27919Orientation.signs 3 0x947597535471)) = box27919_9_gram23_run0 := by decide +kernel

private theorem box27919_9_gram23_run : box27919_9_gram22_left.bind (run row27919Orientation.signs 3 0x947597535471) = box27919_9_gram23_run0 :=
  box27919_9_gram23_run0_eq

private def box27919_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram23_run0 0 0 3 7 (34827709071034) false).map Grid.toRows)
private def box27919_9_gram23_left : Option (Grid 12) := box27919_9_gram23_leftRows.map Grid.ofRows
private theorem box27919_9_gram23_left_eq : splitChild? row27919Orientation.signs box27919_9_gram23_run0 0 0 3 7 (34827709071034) false = box27919_9_gram23_left := by decide +kernel

private def box27919_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram23_run0 0 0 3 7 (34827709071034) true).map Grid.toRows)
private def box27919_9_gram23_right : Option (Grid 12) := box27919_9_gram23_rightRows.map Grid.ofRows
private theorem box27919_9_gram23_right_eq : splitChild? row27919Orientation.signs box27919_9_gram23_run0 0 0 3 7 (34827709071034) true = box27919_9_gram23_right := by decide +kernel

private def box27919_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram23_left.bind (run row27919Orientation.signs 2 0x94759753))).map Grid.toRows)
private def box27919_9_gram24_run0 : Option (Grid 12) := box27919_9_gram24_run0Rows.map Grid.ofRows
private theorem box27919_9_gram24_run0_eq : (box27919_9_gram23_left.bind (run row27919Orientation.signs 2 0x94759753)) = box27919_9_gram24_run0 := by decide +kernel

private theorem box27919_9_gram24_run : box27919_9_gram23_left.bind (run row27919Orientation.signs 2 0x94759753) = box27919_9_gram24_run0 :=
  box27919_9_gram24_run0_eq

private def box27919_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram24_run0 0 0 1 7 (-103427988558199) false).map Grid.toRows)
private def box27919_9_gram24_left : Option (Grid 12) := box27919_9_gram24_leftRows.map Grid.ofRows
private theorem box27919_9_gram24_left_eq : splitChild? row27919Orientation.signs box27919_9_gram24_run0 0 0 1 7 (-103427988558199) false = box27919_9_gram24_left := by decide +kernel

private def box27919_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram24_run0 0 0 1 7 (-103427988558199) true).map Grid.toRows)
private def box27919_9_gram24_right : Option (Grid 12) := box27919_9_gram24_rightRows.map Grid.ofRows
private theorem box27919_9_gram24_right_eq : splitChild? row27919Orientation.signs box27919_9_gram24_run0 0 0 1 7 (-103427988558199) true = box27919_9_gram24_right := by decide +kernel

private def box27919_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram24_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a593a2539253a352a791a395a394a574a17452739173217397539453a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_9_gram25_run0 : Option (Grid 12) := box27919_9_gram25_run0Rows.map Grid.ofRows
private theorem box27919_9_gram25_run0_eq : (box27919_9_gram24_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a593a2539253a352a791a395a394a574a17452739173217397539453a79153413270a1949173975394535471537143717031)) = box27919_9_gram25_run0 := by decide +kernel

private theorem box27919_9_gram25_run : box27919_9_gram24_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a593a2539253a352a791a395a394a574a17452739173217397539453a79153413270a1949173975394535471537143717031) = box27919_9_gram25_run0 :=
  box27919_9_gram25_run0_eq

def box27919_9_gram25 : Tree 12 := .close 32 0x321021a992a532a5a395a574a174a593a2539253a352a791a395a394a574a17452739173217397539453a79153413270a1949173975394535471537143717031
private theorem box27919_9_gram25_checked : box27919_9_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram25_run (by decide +kernel)

private def box27919_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram24_right.bind (run row27919Orientation.signs 28 0x312021a992a532a5a395a295a574a174a593a2539253a352a791a574a17452739753a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_9_gram26_run0 : Option (Grid 12) := box27919_9_gram26_run0Rows.map Grid.ofRows
private theorem box27919_9_gram26_run0_eq : (box27919_9_gram24_right.bind (run row27919Orientation.signs 28 0x312021a992a532a5a395a295a574a174a593a2539253a352a791a574a17452739753a79153413270a1949173975394535471537143717031)) = box27919_9_gram26_run0 := by decide +kernel

private theorem box27919_9_gram26_run : box27919_9_gram24_right.bind (run row27919Orientation.signs 28 0x312021a992a532a5a395a295a574a174a593a2539253a352a791a574a17452739753a79153413270a1949173975394535471537143717031) = box27919_9_gram26_run0 :=
  box27919_9_gram26_run0_eq

def box27919_9_gram26 : Tree 12 := .close 28 0x312021a992a532a5a395a295a574a174a593a2539253a352a791a574a17452739753a79153413270a1949173975394535471537143717031
private theorem box27919_9_gram26_checked : box27919_9_gram26.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram26_run (by decide +kernel)

def box27919_9_gram24 : Tree 12 := .split 2 0x94759753 1 7 (-103427988558199) box27919_9_gram25 box27919_9_gram26
private theorem box27919_9_gram24_checked : box27919_9_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram24_run box27919_9_gram24_left_eq box27919_9_gram24_right_eq box27919_9_gram25_checked box27919_9_gram26_checked

private def box27919_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram23_right.bind (run row27919Orientation.signs 6 0x975385718541534181734371))).map Grid.toRows)
private def box27919_9_gram27_run0 : Option (Grid 12) := box27919_9_gram27_run0Rows.map Grid.ofRows
private theorem box27919_9_gram27_run0_eq : (box27919_9_gram23_right.bind (run row27919Orientation.signs 6 0x975385718541534181734371)) = box27919_9_gram27_run0 := by decide +kernel

private theorem box27919_9_gram27_run : box27919_9_gram23_right.bind (run row27919Orientation.signs 6 0x975385718541534181734371) = box27919_9_gram27_run0 :=
  box27919_9_gram27_run0_eq

private def box27919_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram27_run0 0 0 1 7 (-103427988558199) false).map Grid.toRows)
private def box27919_9_gram27_left : Option (Grid 12) := box27919_9_gram27_leftRows.map Grid.ofRows
private theorem box27919_9_gram27_left_eq : splitChild? row27919Orientation.signs box27919_9_gram27_run0 0 0 1 7 (-103427988558199) false = box27919_9_gram27_left := by decide +kernel

private def box27919_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram27_run0 0 0 1 7 (-103427988558199) true).map Grid.toRows)
private def box27919_9_gram27_right : Option (Grid 12) := box27919_9_gram27_rightRows.map Grid.ofRows
private theorem box27919_9_gram27_right_eq : splitChild? row27919Orientation.signs box27919_9_gram27_run0 0 0 1 7 (-103427988558199) true = box27919_9_gram27_right := by decide +kernel

private def box27919_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram27_left.bind (run row27919Orientation.signs 32 0xa192a15291529132213092a532a5a395a574a174a793a593a2539253a3525287a395a574a791a1748573827391739753a79153413270a1949173945354714371827132717031))).map Grid.toRows)
private def box27919_9_gram28_run0 : Option (Grid 12) := box27919_9_gram28_run0Rows.map Grid.ofRows
private theorem box27919_9_gram28_run0_eq : (box27919_9_gram27_left.bind (run row27919Orientation.signs 32 0xa192a15291529132213092a532a5a395a574a174a793a593a2539253a3525287a395a574a791a1748573827391739753a79153413270a1949173945354714371827132717031)) = box27919_9_gram28_run0 := by decide +kernel

private def box27919_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram28_run0.bind (run row27919Orientation.signs 3 0xa192a1529152))).map Grid.toRows)
private def box27919_9_gram28_run32 : Option (Grid 12) := box27919_9_gram28_run32Rows.map Grid.ofRows
private theorem box27919_9_gram28_run32_eq : (box27919_9_gram28_run0.bind (run row27919Orientation.signs 3 0xa192a1529152)) = box27919_9_gram28_run32 := by decide +kernel

private theorem box27919_9_gram28_run : box27919_9_gram27_left.bind (run row27919Orientation.signs 35 0xa192a15291529132213092a532a5a395a574a174a793a593a2539253a3525287a395a574a791a1748573827391739753a79153413270a1949173945354714371827132717031) = box27919_9_gram28_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0xa192a15291529132213092a532a5a395a574a174a793a593a2539253a3525287a395a574a791a1748573827391739753a79153413270a1949173945354714371827132717031 box27919_9_gram28_run0_eq (box27919_9_gram28_run32_eq)

def box27919_9_gram28 : Tree 12 := .close 35 0xa192a15291529132213092a532a5a395a574a174a793a593a2539253a3525287a395a574a791a1748573827391739753a79153413270a1949173945354714371827132717031
private theorem box27919_9_gram28_checked : box27919_9_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram28_run (by decide +kernel)

private def box27919_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram27_right.bind (run row27919Orientation.signs 29 0x321021a992a532a5a395a574a174a793a593a253a352a395a5749253a791a1745273917321739753a79153413270a19491739453547143717031))).map Grid.toRows)
private def box27919_9_gram29_run0 : Option (Grid 12) := box27919_9_gram29_run0Rows.map Grid.ofRows
private theorem box27919_9_gram29_run0_eq : (box27919_9_gram27_right.bind (run row27919Orientation.signs 29 0x321021a992a532a5a395a574a174a793a593a253a352a395a5749253a791a1745273917321739753a79153413270a19491739453547143717031)) = box27919_9_gram29_run0 := by decide +kernel

private theorem box27919_9_gram29_run : box27919_9_gram27_right.bind (run row27919Orientation.signs 29 0x321021a992a532a5a395a574a174a793a593a253a352a395a5749253a791a1745273917321739753a79153413270a19491739453547143717031) = box27919_9_gram29_run0 :=
  box27919_9_gram29_run0_eq

def box27919_9_gram29 : Tree 12 := .close 29 0x321021a992a532a5a395a574a174a793a593a253a352a395a5749253a791a1745273917321739753a79153413270a19491739453547143717031
private theorem box27919_9_gram29_checked : box27919_9_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram29_run (by decide +kernel)

def box27919_9_gram27 : Tree 12 := .split 6 0x975385718541534181734371 1 7 (-103427988558199) box27919_9_gram28 box27919_9_gram29
private theorem box27919_9_gram27_checked : box27919_9_gram27.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram27_run box27919_9_gram27_left_eq box27919_9_gram27_right_eq box27919_9_gram28_checked box27919_9_gram29_checked

def box27919_9_gram23 : Tree 12 := .split 3 0x947597535471 3 7 (34827709071034) box27919_9_gram24 box27919_9_gram27
private theorem box27919_9_gram23_checked : box27919_9_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram23_run box27919_9_gram23_left_eq box27919_9_gram23_right_eq box27919_9_gram24_checked box27919_9_gram27_checked

private def box27919_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram22_right.bind (run row27919Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27919_9_gram30_run0 : Option (Grid 12) := box27919_9_gram30_run0Rows.map Grid.ofRows
private theorem box27919_9_gram30_run0_eq : (box27919_9_gram22_right.bind (run row27919Orientation.signs 2 0x85415471)) = box27919_9_gram30_run0 := by decide +kernel

private theorem box27919_9_gram30_run : box27919_9_gram22_right.bind (run row27919Orientation.signs 2 0x85415471) = box27919_9_gram30_run0 :=
  box27919_9_gram30_run0_eq

private def box27919_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram30_run0 0 0 3 7 (34827709071034) false).map Grid.toRows)
private def box27919_9_gram30_left : Option (Grid 12) := box27919_9_gram30_leftRows.map Grid.ofRows
private theorem box27919_9_gram30_left_eq : splitChild? row27919Orientation.signs box27919_9_gram30_run0 0 0 3 7 (34827709071034) false = box27919_9_gram30_left := by decide +kernel

private def box27919_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram30_run0 0 0 3 7 (34827709071034) true).map Grid.toRows)
private def box27919_9_gram30_right : Option (Grid 12) := box27919_9_gram30_rightRows.map Grid.ofRows
private theorem box27919_9_gram30_right_eq : splitChild? row27919Orientation.signs box27919_9_gram30_run0 0 0 3 7 (34827709071034) true = box27919_9_gram30_right := by decide +kernel

private theorem box27919_9_gram31_run : box27919_9_gram30_left.bind (run row27919Orientation.signs 0 0x0) = box27919_9_gram30_left :=
  run_from_zero row27919Orientation.signs 0 box27919_9_gram30_left

private def box27919_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram30_left 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27919_9_gram31_left : Option (Grid 12) := box27919_9_gram31_leftRows.map Grid.ofRows
private theorem box27919_9_gram31_left_eq : splitChild? row27919Orientation.signs box27919_9_gram30_left 0 0 1 7 (-80539250930689) false = box27919_9_gram31_left := by decide +kernel

private def box27919_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram30_left 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27919_9_gram31_right : Option (Grid 12) := box27919_9_gram31_rightRows.map Grid.ofRows
private theorem box27919_9_gram31_right_eq : splitChild? row27919Orientation.signs box27919_9_gram30_left 0 0 1 7 (-80539250930689) true = box27919_9_gram31_right := by decide +kernel

private def box27919_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram31_left.bind (run row27919Orientation.signs 28 0x63977632639776326397763263b99673763263b9b3529681b3756184987352739173975376536152b7815341327063878173547143717031))).map Grid.toRows)
private def box27919_9_gram32_run0 : Option (Grid 12) := box27919_9_gram32_run0Rows.map Grid.ofRows
private theorem box27919_9_gram32_run0_eq : (box27919_9_gram31_left.bind (run row27919Orientation.signs 28 0x63977632639776326397763263b99673763263b9b3529681b3756184987352739173975376536152b7815341327063878173547143717031)) = box27919_9_gram32_run0 := by decide +kernel

private theorem box27919_9_gram32_run : box27919_9_gram31_left.bind (run row27919Orientation.signs 28 0x63977632639776326397763263b99673763263b9b3529681b3756184987352739173975376536152b7815341327063878173547143717031) = box27919_9_gram32_run0 :=
  box27919_9_gram32_run0_eq

private def box27919_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram32_run0 0 0 3 7 (29072557966474) false).map Grid.toRows)
private def box27919_9_gram32_left : Option (Grid 12) := box27919_9_gram32_leftRows.map Grid.ofRows
private theorem box27919_9_gram32_left_eq : splitChild? row27919Orientation.signs box27919_9_gram32_run0 0 0 3 7 (29072557966474) false = box27919_9_gram32_left := by decide +kernel

private def box27919_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram32_run0 0 0 3 7 (29072557966474) true).map Grid.toRows)
private def box27919_9_gram32_right : Option (Grid 12) := box27919_9_gram32_rightRows.map Grid.ofRows
private theorem box27919_9_gram32_right_eq : splitChild? row27919Orientation.signs box27919_9_gram32_run0 0 0 3 7 (29072557966474) true = box27919_9_gram32_right := by decide +kernel

private def box27919_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram32_left.bind (run row27919Orientation.signs 32 0x32b9b28792a6a295b375a574967397327632b78163b9638792a6a796a276b3759673b1527632b781327063b96387b375b78396738273817321739753925370313270))).map Grid.toRows)
private def box27919_9_gram33_run0 : Option (Grid 12) := box27919_9_gram33_run0Rows.map Grid.ofRows
private theorem box27919_9_gram33_run0_eq : (box27919_9_gram32_left.bind (run row27919Orientation.signs 32 0x32b9b28792a6a295b375a574967397327632b78163b9638792a6a796a276b3759673b1527632b781327063b96387b375b78396738273817321739753925370313270)) = box27919_9_gram33_run0 := by decide +kernel

private def box27919_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram33_run0.bind (run row27919Orientation.signs 1 0x32b9))).map Grid.toRows)
private def box27919_9_gram33_run32 : Option (Grid 12) := box27919_9_gram33_run32Rows.map Grid.ofRows
private theorem box27919_9_gram33_run32_eq : (box27919_9_gram33_run0.bind (run row27919Orientation.signs 1 0x32b9)) = box27919_9_gram33_run32 := by decide +kernel

private theorem box27919_9_gram33_run : box27919_9_gram32_left.bind (run row27919Orientation.signs 33 0x32b9b28792a6a295b375a574967397327632b78163b9638792a6a796a276b3759673b1527632b781327063b96387b375b78396738273817321739753925370313270) = box27919_9_gram33_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x32b9b28792a6a295b375a574967397327632b78163b9638792a6a796a276b3759673b1527632b781327063b96387b375b78396738273817321739753925370313270 box27919_9_gram33_run0_eq (box27919_9_gram33_run32_eq)

def box27919_9_gram33 : Tree 12 := .close 33 0x32b9b28792a6a295b375a574967397327632b78163b9638792a6a796a276b3759673b1527632b781327063b96387b375b78396738273817321739753925370313270
private theorem box27919_9_gram33_checked : box27919_9_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram33_run (by decide +kernel)

private def box27919_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram32_right.bind (run row27919Orientation.signs 32 0x907370929072973292a6a295a574a76490537632a7916481639792a6a276a194967352739173617350739753925376325341943132706397638791738173975376325371437170313270))).map Grid.toRows)
private def box27919_9_gram34_run0 : Option (Grid 12) := box27919_9_gram34_run0Rows.map Grid.ofRows
private theorem box27919_9_gram34_run0_eq : (box27919_9_gram32_right.bind (run row27919Orientation.signs 32 0x907370929072973292a6a295a574a76490537632a7916481639792a6a276a194967352739173617350739753925376325341943132706397638791738173975376325371437170313270)) = box27919_9_gram34_run0 := by decide +kernel

private def box27919_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram34_run0.bind (run row27919Orientation.signs 5 0x907370929072973292a6))).map Grid.toRows)
private def box27919_9_gram34_run32 : Option (Grid 12) := box27919_9_gram34_run32Rows.map Grid.ofRows
private theorem box27919_9_gram34_run32_eq : (box27919_9_gram34_run0.bind (run row27919Orientation.signs 5 0x907370929072973292a6)) = box27919_9_gram34_run32 := by decide +kernel

private theorem box27919_9_gram34_run : box27919_9_gram32_right.bind (run row27919Orientation.signs 37 0x907370929072973292a6a295a574a76490537632a7916481639792a6a276a194967352739173617350739753925376325341943132706397638791738173975376325371437170313270) = box27919_9_gram34_run32 :=
  run_from_eq row27919Orientation.signs 32 5 0x907370929072973292a6a295a574a76490537632a7916481639792a6a276a194967352739173617350739753925376325341943132706397638791738173975376325371437170313270 box27919_9_gram34_run0_eq (box27919_9_gram34_run32_eq)

def box27919_9_gram34 : Tree 12 := .close 37 0x907370929072973292a6a295a574a76490537632a7916481639792a6a276a194967352739173617350739753925376325341943132706397638791738173975376325371437170313270
private theorem box27919_9_gram34_checked : box27919_9_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram34_run (by decide +kernel)

def box27919_9_gram32 : Tree 12 := .split 28 0x63977632639776326397763263b99673763263b9b3529681b3756184987352739173975376536152b7815341327063878173547143717031 3 7 (29072557966474) box27919_9_gram33 box27919_9_gram34
private theorem box27919_9_gram32_checked : box27919_9_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram32_run box27919_9_gram32_left_eq box27919_9_gram32_right_eq box27919_9_gram33_checked box27919_9_gram34_checked

private def box27919_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram31_right.bind (run row27919Orientation.signs 32 0x63977632639776326397763263979673763263b9b3529681768194506387b37561849873527391739853975390536152b7818471534150414031327081735073547143717031))).map Grid.toRows)
private def box27919_9_gram35_run0 : Option (Grid 12) := box27919_9_gram35_run0Rows.map Grid.ofRows
private theorem box27919_9_gram35_run0_eq : (box27919_9_gram31_right.bind (run row27919Orientation.signs 32 0x63977632639776326397763263979673763263b9b3529681768194506387b37561849873527391739853975390536152b7818471534150414031327081735073547143717031)) = box27919_9_gram35_run0 := by decide +kernel

private def box27919_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram35_run0.bind (run row27919Orientation.signs 3 0x639776326397))).map Grid.toRows)
private def box27919_9_gram35_run32 : Option (Grid 12) := box27919_9_gram35_run32Rows.map Grid.ofRows
private theorem box27919_9_gram35_run32_eq : (box27919_9_gram35_run0.bind (run row27919Orientation.signs 3 0x639776326397)) = box27919_9_gram35_run32 := by decide +kernel

private theorem box27919_9_gram35_run : box27919_9_gram31_right.bind (run row27919Orientation.signs 35 0x63977632639776326397763263979673763263b9b3529681768194506387b37561849873527391739853975390536152b7818471534150414031327081735073547143717031) = box27919_9_gram35_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0x63977632639776326397763263979673763263b9b3529681768194506387b37561849873527391739853975390536152b7818471534150414031327081735073547143717031 box27919_9_gram35_run0_eq (box27919_9_gram35_run32_eq)

private def box27919_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram35_run32 0 0 3 7 (29072557966474) false).map Grid.toRows)
private def box27919_9_gram35_left : Option (Grid 12) := box27919_9_gram35_leftRows.map Grid.ofRows
private theorem box27919_9_gram35_left_eq : splitChild? row27919Orientation.signs box27919_9_gram35_run32 0 0 3 7 (29072557966474) false = box27919_9_gram35_left := by decide +kernel

private def box27919_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram35_run32 0 0 3 7 (29072557966474) true).map Grid.toRows)
private def box27919_9_gram35_right : Option (Grid 12) := box27919_9_gram35_rightRows.map Grid.ofRows
private theorem box27919_9_gram35_right_eq : splitChild? row27919Orientation.signs box27919_9_gram35_run32 0 0 3 7 (29072557966474) true = box27919_9_gram35_right := by decide +kernel

private def box27919_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram35_left.bind (run row27919Orientation.signs 32 0x312032b992a6a295a265a574a76496736573925365b27632a7916481327063b96387b28792b6b375a194b783b283708396738273527391738173617321738073975370313270))).map Grid.toRows)
private def box27919_9_gram36_run0 : Option (Grid 12) := box27919_9_gram36_run0Rows.map Grid.ofRows
private theorem box27919_9_gram36_run0_eq : (box27919_9_gram35_left.bind (run row27919Orientation.signs 32 0x312032b992a6a295a265a574a76496736573925365b27632a7916481327063b96387b28792b6b375a194b783b283708396738273527391738173617321738073975370313270)) = box27919_9_gram36_run0 := by decide +kernel

private def box27919_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram36_run0.bind (run row27919Orientation.signs 3 0x312032b992a6))).map Grid.toRows)
private def box27919_9_gram36_run32 : Option (Grid 12) := box27919_9_gram36_run32Rows.map Grid.ofRows
private theorem box27919_9_gram36_run32_eq : (box27919_9_gram36_run0.bind (run row27919Orientation.signs 3 0x312032b992a6)) = box27919_9_gram36_run32 := by decide +kernel

private theorem box27919_9_gram36_run : box27919_9_gram35_left.bind (run row27919Orientation.signs 35 0x312032b992a6a295a265a574a76496736573925365b27632a7916481327063b96387b28792b6b375a194b783b283708396738273527391738173617321738073975370313270) = box27919_9_gram36_run32 :=
  run_from_eq row27919Orientation.signs 32 3 0x312032b992a6a295a265a574a76496736573925365b27632a7916481327063b96387b28792b6b375a194b783b283708396738273527391738173617321738073975370313270 box27919_9_gram36_run0_eq (box27919_9_gram36_run32_eq)

def box27919_9_gram36 : Tree 12 := .close 35 0x312032b992a6a295a265a574a76496736573925365b27632a7916481327063b96387b28792b6b375a194b783b283708396738273527391738173617321738073975370313270
private theorem box27919_9_gram36_checked : box27919_9_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram36_run (by decide +kernel)

private def box27919_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram35_right.bind (run row27919Orientation.signs 30 0xb795b7839573b753b3929732b28792a6a27696738273975392537632a791b7815341327063976387a194527391738173975376325371437170313270))).map Grid.toRows)
private def box27919_9_gram37_run0 : Option (Grid 12) := box27919_9_gram37_run0Rows.map Grid.ofRows
private theorem box27919_9_gram37_run0_eq : (box27919_9_gram35_right.bind (run row27919Orientation.signs 30 0xb795b7839573b753b3929732b28792a6a27696738273975392537632a791b7815341327063976387a194527391738173975376325371437170313270)) = box27919_9_gram37_run0 := by decide +kernel

private theorem box27919_9_gram37_run : box27919_9_gram35_right.bind (run row27919Orientation.signs 30 0xb795b7839573b753b3929732b28792a6a27696738273975392537632a791b7815341327063976387a194527391738173975376325371437170313270) = box27919_9_gram37_run0 :=
  box27919_9_gram37_run0_eq

def box27919_9_gram37 : Tree 12 := .close 30 0xb795b7839573b753b3929732b28792a6a27696738273975392537632a791b7815341327063976387a194527391738173975376325371437170313270
private theorem box27919_9_gram37_checked : box27919_9_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram37_run (by decide +kernel)

def box27919_9_gram35 : Tree 12 := .split 35 0x63977632639776326397763263979673763263b9b3529681768194506387b37561849873527391739853975390536152b7818471534150414031327081735073547143717031 3 7 (29072557966474) box27919_9_gram36 box27919_9_gram37
private theorem box27919_9_gram35_checked : box27919_9_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram35_run box27919_9_gram35_left_eq box27919_9_gram35_right_eq box27919_9_gram36_checked box27919_9_gram37_checked

def box27919_9_gram31 : Tree 12 := .split 0 0x0 1 7 (-80539250930689) box27919_9_gram32 box27919_9_gram35
private theorem box27919_9_gram31_checked : box27919_9_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram31_run box27919_9_gram31_left_eq box27919_9_gram31_right_eq box27919_9_gram32_checked box27919_9_gram35_checked

private def box27919_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram30_right.bind (run row27919Orientation.signs 2 0x94759753))).map Grid.toRows)
private def box27919_9_gram38_run0 : Option (Grid 12) := box27919_9_gram38_run0Rows.map Grid.ofRows
private theorem box27919_9_gram38_run0_eq : (box27919_9_gram30_right.bind (run row27919Orientation.signs 2 0x94759753)) = box27919_9_gram38_run0 := by decide +kernel

private theorem box27919_9_gram38_run : box27919_9_gram30_right.bind (run row27919Orientation.signs 2 0x94759753) = box27919_9_gram38_run0 :=
  box27919_9_gram38_run0_eq

private def box27919_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram38_run0 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27919_9_gram38_left : Option (Grid 12) := box27919_9_gram38_leftRows.map Grid.ofRows
private theorem box27919_9_gram38_left_eq : splitChild? row27919Orientation.signs box27919_9_gram38_run0 0 0 1 7 (-80539250930689) false = box27919_9_gram38_left := by decide +kernel

private def box27919_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram38_run0 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27919_9_gram38_right : Option (Grid 12) := box27919_9_gram38_rightRows.map Grid.ofRows
private theorem box27919_9_gram38_right_eq : splitChild? row27919Orientation.signs box27919_9_gram38_run0 0 0 1 7 (-80539250930689) true = box27919_9_gram38_right := by decide +kernel

private def box27919_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram38_left.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_9_gram39_run0 : Option (Grid 12) := box27919_9_gram39_run0Rows.map Grid.ofRows
private theorem box27919_9_gram39_run0_eq : (box27919_9_gram38_left.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_9_gram39_run0 := by decide +kernel

private theorem box27919_9_gram39_run : box27919_9_gram38_left.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_9_gram39_run0 :=
  box27919_9_gram39_run0_eq

private def box27919_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram39_run0 0 0 3 7 (40582860175594) false).map Grid.toRows)
private def box27919_9_gram39_left : Option (Grid 12) := box27919_9_gram39_leftRows.map Grid.ofRows
private theorem box27919_9_gram39_left_eq : splitChild? row27919Orientation.signs box27919_9_gram39_run0 0 0 3 7 (40582860175594) false = box27919_9_gram39_left := by decide +kernel

private def box27919_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram39_run0 0 0 3 7 (40582860175594) true).map Grid.toRows)
private def box27919_9_gram39_right : Option (Grid 12) := box27919_9_gram39_rightRows.map Grid.ofRows
private theorem box27919_9_gram39_right_eq : splitChild? row27919Orientation.signs box27919_9_gram39_run0 0 0 3 7 (40582860175594) true = box27919_9_gram39_right := by decide +kernel

private def box27919_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram39_left.bind (run row27919Orientation.signs 23 0x312021a992a532a5a395a295a574a174a793a593a253a352a5749253a791a1945273943132709173975343717031))).map Grid.toRows)
private def box27919_9_gram40_run0 : Option (Grid 12) := box27919_9_gram40_run0Rows.map Grid.ofRows
private theorem box27919_9_gram40_run0_eq : (box27919_9_gram39_left.bind (run row27919Orientation.signs 23 0x312021a992a532a5a395a295a574a174a793a593a253a352a5749253a791a1945273943132709173975343717031)) = box27919_9_gram40_run0 := by decide +kernel

private theorem box27919_9_gram40_run : box27919_9_gram39_left.bind (run row27919Orientation.signs 23 0x312021a992a532a5a395a295a574a174a793a593a253a352a5749253a791a1945273943132709173975343717031) = box27919_9_gram40_run0 :=
  box27919_9_gram40_run0_eq

def box27919_9_gram40 : Tree 12 := .close 23 0x312021a992a532a5a395a295a574a174a793a593a253a352a5749253a791a1945273943132709173975343717031
private theorem box27919_9_gram40_checked : box27919_9_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram40_run (by decide +kernel)

private def box27919_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram39_right.bind (run row27919Orientation.signs 22 0x7032327170312130732032a5a395a574a793a593a352a574a791a19452739173975394535341327043717031))).map Grid.toRows)
private def box27919_9_gram41_run0 : Option (Grid 12) := box27919_9_gram41_run0Rows.map Grid.ofRows
private theorem box27919_9_gram41_run0_eq : (box27919_9_gram39_right.bind (run row27919Orientation.signs 22 0x7032327170312130732032a5a395a574a793a593a352a574a791a19452739173975394535341327043717031)) = box27919_9_gram41_run0 := by decide +kernel

private theorem box27919_9_gram41_run : box27919_9_gram39_right.bind (run row27919Orientation.signs 22 0x7032327170312130732032a5a395a574a793a593a352a574a791a19452739173975394535341327043717031) = box27919_9_gram41_run0 :=
  box27919_9_gram41_run0_eq

def box27919_9_gram41 : Tree 12 := .close 22 0x7032327170312130732032a5a395a574a793a593a352a574a791a19452739173975394535341327043717031
private theorem box27919_9_gram41_checked : box27919_9_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram41_run (by decide +kernel)

def box27919_9_gram39 : Tree 12 := .split 3 0x534154714371 3 7 (40582860175594) box27919_9_gram40 box27919_9_gram41
private theorem box27919_9_gram39_checked : box27919_9_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram39_run box27919_9_gram39_left_eq box27919_9_gram39_right_eq box27919_9_gram40_checked box27919_9_gram41_checked

private def box27919_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram38_right.bind (run row27919Orientation.signs 9 0x905361525341403185715471437150717031))).map Grid.toRows)
private def box27919_9_gram42_run0 : Option (Grid 12) := box27919_9_gram42_run0Rows.map Grid.ofRows
private theorem box27919_9_gram42_run0_eq : (box27919_9_gram38_right.bind (run row27919Orientation.signs 9 0x905361525341403185715471437150717031)) = box27919_9_gram42_run0 := by decide +kernel

private theorem box27919_9_gram42_run : box27919_9_gram38_right.bind (run row27919Orientation.signs 9 0x905361525341403185715471437150717031) = box27919_9_gram42_run0 :=
  box27919_9_gram42_run0_eq

private def box27919_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram42_run0 0 0 3 7 (40582860175594) false).map Grid.toRows)
private def box27919_9_gram42_left : Option (Grid 12) := box27919_9_gram42_leftRows.map Grid.ofRows
private theorem box27919_9_gram42_left_eq : splitChild? row27919Orientation.signs box27919_9_gram42_run0 0 0 3 7 (40582860175594) false = box27919_9_gram42_left := by decide +kernel

private def box27919_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_9_gram42_run0 0 0 3 7 (40582860175594) true).map Grid.toRows)
private def box27919_9_gram42_right : Option (Grid 12) := box27919_9_gram42_rightRows.map Grid.ofRows
private theorem box27919_9_gram42_right_eq : splitChild? row27919Orientation.signs box27919_9_gram42_run0 0 0 3 7 (40582860175594) true = box27919_9_gram42_right := by decide +kernel

private def box27919_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram42_left.bind (run row27919Orientation.signs 19 0x732032a5a395a574a793a593a352a574a791a194527391739753534194505073437170313270))).map Grid.toRows)
private def box27919_9_gram43_run0 : Option (Grid 12) := box27919_9_gram43_run0Rows.map Grid.ofRows
private theorem box27919_9_gram43_run0_eq : (box27919_9_gram42_left.bind (run row27919Orientation.signs 19 0x732032a5a395a574a793a593a352a574a791a194527391739753534194505073437170313270)) = box27919_9_gram43_run0 := by decide +kernel

private theorem box27919_9_gram43_run : box27919_9_gram42_left.bind (run row27919Orientation.signs 19 0x732032a5a395a574a793a593a352a574a791a194527391739753534194505073437170313270) = box27919_9_gram43_run0 :=
  box27919_9_gram43_run0_eq

def box27919_9_gram43 : Tree 12 := .close 19 0x732032a5a395a574a793a593a352a574a791a194527391739753534194505073437170313270
private theorem box27919_9_gram43_checked : box27919_9_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box27919_9_gram43_run (by decide +kernel)

private def box27919_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram42_right.bind (run row27919Orientation.signs 32 0xa5323271213032a5a395a574a764a793a593a3527632648163976197a276a5747632a79163b9b375a19496737632945063b9b387b78585735273917350739753905363727652b352968198715341504140313270618498735273917381739753437170313270))).map Grid.toRows)
private def box27919_9_gram44_run0 : Option (Grid 12) := box27919_9_gram44_run0Rows.map Grid.ofRows
private theorem box27919_9_gram44_run0_eq : (box27919_9_gram42_right.bind (run row27919Orientation.signs 32 0xa5323271213032a5a395a574a764a793a593a3527632648163976197a276a5747632a79163b9b375a19496737632945063b9b387b78585735273917350739753905363727652b352968198715341504140313270618498735273917381739753437170313270)) = box27919_9_gram44_run0 := by decide +kernel

private def box27919_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_9_gram44_run0.bind (run row27919Orientation.signs 19 0xa5323271213032a5a395a574a764a793a593a3527632648163976197a276a5747632a79163b9))).map Grid.toRows)
private def box27919_9_gram44_run32 : Option (Grid 12) := box27919_9_gram44_run32Rows.map Grid.ofRows
private theorem box27919_9_gram44_run32_eq : (box27919_9_gram44_run0.bind (run row27919Orientation.signs 19 0xa5323271213032a5a395a574a764a793a593a3527632648163976197a276a5747632a79163b9)) = box27919_9_gram44_run32 := by decide +kernel

private theorem box27919_9_gram44_run : box27919_9_gram42_right.bind (run row27919Orientation.signs 51 0xa5323271213032a5a395a574a764a793a593a3527632648163976197a276a5747632a79163b9b375a19496737632945063b9b387b78585735273917350739753905363727652b352968198715341504140313270618498735273917381739753437170313270) = box27919_9_gram44_run32 :=
  run_from_eq row27919Orientation.signs 32 19 0xa5323271213032a5a395a574a764a793a593a3527632648163976197a276a5747632a79163b9b375a19496737632945063b9b387b78585735273917350739753905363727652b352968198715341504140313270618498735273917381739753437170313270 box27919_9_gram44_run0_eq (box27919_9_gram44_run32_eq)

def box27919_9_gram44 : Tree 12 := .close 51 0xa5323271213032a5a395a574a764a793a593a3527632648163976197a276a5747632a79163b9b375a19496737632945063b9b387b78585735273917350739753905363727652b352968198715341504140313270618498735273917381739753437170313270
private theorem box27919_9_gram44_checked : box27919_9_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box27919_9_gram44_run (by decide +kernel)

def box27919_9_gram42 : Tree 12 := .split 9 0x905361525341403185715471437150717031 3 7 (40582860175594) box27919_9_gram43 box27919_9_gram44
private theorem box27919_9_gram42_checked : box27919_9_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram38_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram42_run box27919_9_gram42_left_eq box27919_9_gram42_right_eq box27919_9_gram43_checked box27919_9_gram44_checked

def box27919_9_gram38 : Tree 12 := .split 2 0x94759753 1 7 (-80539250930689) box27919_9_gram39 box27919_9_gram42
private theorem box27919_9_gram38_checked : box27919_9_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram38_run box27919_9_gram38_left_eq box27919_9_gram38_right_eq box27919_9_gram39_checked box27919_9_gram42_checked

def box27919_9_gram30 : Tree 12 := .split 2 0x85415471 3 7 (34827709071034) box27919_9_gram31 box27919_9_gram38
private theorem box27919_9_gram30_checked : box27919_9_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box27919_9_gram30_run box27919_9_gram30_left_eq box27919_9_gram30_right_eq box27919_9_gram31_checked box27919_9_gram38_checked

def box27919_9_gram22 : Tree 12 := .split 2 0x43759783 1 7 (-91983619744444) box27919_9_gram23 box27919_9_gram30
theorem box27919_9_gram22_checked : box27919_9_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box27919_9_gram22_run box27919_9_gram22_left_eq box27919_9_gram22_right_eq box27919_9_gram23_checked box27919_9_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
