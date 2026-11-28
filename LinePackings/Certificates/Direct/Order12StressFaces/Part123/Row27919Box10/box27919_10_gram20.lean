module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

/-! # Gram checks for row 27919 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram19_left.bind (run row27919Orientation.signs 2 0x43759783))).map Grid.toRows)
private def box27919_10_gram20_run0 : Option (Grid 12) := box27919_10_gram20_run0Rows.map Grid.ofRows
private theorem box27919_10_gram20_run0_eq : (box27919_10_gram19_left.bind (run row27919Orientation.signs 2 0x43759783)) = box27919_10_gram20_run0 := by decide +kernel

private theorem box27919_10_gram20_run : box27919_10_gram19_left.bind (run row27919Orientation.signs 2 0x43759783) = box27919_10_gram20_run0 :=
  box27919_10_gram20_run0_eq

private def box27919_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram20_run0 0 0 1 7 (-92325316922573) false).map Grid.toRows)
private def box27919_10_gram20_left : Option (Grid 12) := box27919_10_gram20_leftRows.map Grid.ofRows
private theorem box27919_10_gram20_left_eq : splitChild? row27919Orientation.signs box27919_10_gram20_run0 0 0 1 7 (-92325316922573) false = box27919_10_gram20_left := by decide +kernel

private def box27919_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram20_run0 0 0 1 7 (-92325316922573) true).map Grid.toRows)
private def box27919_10_gram20_right : Option (Grid 12) := box27919_10_gram20_rightRows.map Grid.ofRows
private theorem box27919_10_gram20_right_eq : splitChild? row27919Orientation.signs box27919_10_gram20_run0 0 0 1 7 (-92325316922573) true = box27919_10_gram20_right := by decide +kernel

private def box27919_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram20_left.bind (run row27919Orientation.signs 3 0x947597535471))).map Grid.toRows)
private def box27919_10_gram21_run0 : Option (Grid 12) := box27919_10_gram21_run0Rows.map Grid.ofRows
private theorem box27919_10_gram21_run0_eq : (box27919_10_gram20_left.bind (run row27919Orientation.signs 3 0x947597535471)) = box27919_10_gram21_run0 := by decide +kernel

private theorem box27919_10_gram21_run : box27919_10_gram20_left.bind (run row27919Orientation.signs 3 0x947597535471) = box27919_10_gram21_run0 :=
  box27919_10_gram21_run0_eq

private def box27919_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram21_run0 0 0 3 7 (35871091317407) false).map Grid.toRows)
private def box27919_10_gram21_left : Option (Grid 12) := box27919_10_gram21_leftRows.map Grid.ofRows
private theorem box27919_10_gram21_left_eq : splitChild? row27919Orientation.signs box27919_10_gram21_run0 0 0 3 7 (35871091317407) false = box27919_10_gram21_left := by decide +kernel

private def box27919_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram21_run0 0 0 3 7 (35871091317407) true).map Grid.toRows)
private def box27919_10_gram21_right : Option (Grid 12) := box27919_10_gram21_rightRows.map Grid.ofRows
private theorem box27919_10_gram21_right_eq : splitChild? row27919Orientation.signs box27919_10_gram21_run0 0 0 3 7 (35871091317407) true = box27919_10_gram21_right := by decide +kernel

private def box27919_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram21_left.bind (run row27919Orientation.signs 2 0x94759753))).map Grid.toRows)
private def box27919_10_gram22_run0 : Option (Grid 12) := box27919_10_gram22_run0Rows.map Grid.ofRows
private theorem box27919_10_gram22_run0_eq : (box27919_10_gram21_left.bind (run row27919Orientation.signs 2 0x94759753)) = box27919_10_gram22_run0 := by decide +kernel

private theorem box27919_10_gram22_run : box27919_10_gram21_left.bind (run row27919Orientation.signs 2 0x94759753) = box27919_10_gram22_run0 :=
  box27919_10_gram22_run0_eq

private def box27919_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram22_run0 0 0 1 7 (-103645249932293) false).map Grid.toRows)
private def box27919_10_gram22_left : Option (Grid 12) := box27919_10_gram22_leftRows.map Grid.ofRows
private theorem box27919_10_gram22_left_eq : splitChild? row27919Orientation.signs box27919_10_gram22_run0 0 0 1 7 (-103645249932293) false = box27919_10_gram22_left := by decide +kernel

private def box27919_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram22_run0 0 0 1 7 (-103645249932293) true).map Grid.toRows)
private def box27919_10_gram22_right : Option (Grid 12) := box27919_10_gram22_rightRows.map Grid.ofRows
private theorem box27919_10_gram22_right_eq : splitChild? row27919Orientation.signs box27919_10_gram22_run0 0 0 1 7 (-103645249932293) true = box27919_10_gram22_right := by decide +kernel

private def box27919_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram22_left.bind (run row27919Orientation.signs 27 0x32a5a395a593a352a532a23132a5a395a574a174a791a1745273917321739753a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram23_run0 : Option (Grid 12) := box27919_10_gram23_run0Rows.map Grid.ofRows
private theorem box27919_10_gram23_run0_eq : (box27919_10_gram22_left.bind (run row27919Orientation.signs 27 0x32a5a395a593a352a532a23132a5a395a574a174a791a1745273917321739753a79153413270a1949173975394535471537143717031)) = box27919_10_gram23_run0 := by decide +kernel

private theorem box27919_10_gram23_run : box27919_10_gram22_left.bind (run row27919Orientation.signs 27 0x32a5a395a593a352a532a23132a5a395a574a174a791a1745273917321739753a79153413270a1949173975394535471537143717031) = box27919_10_gram23_run0 :=
  box27919_10_gram23_run0_eq

def box27919_10_gram23 : Tree 12 := .close 27 0x32a5a395a593a352a532a23132a5a395a574a174a791a1745273917321739753a79153413270a1949173975394535471537143717031
private theorem box27919_10_gram23_checked : box27919_10_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram23_run (by decide +kernel)

private def box27919_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram22_right.bind (run row27919Orientation.signs 20 0x732032a5a395a574a593a352a791a574a174a791a194527391739753945353413270547143717031))).map Grid.toRows)
private def box27919_10_gram24_run0 : Option (Grid 12) := box27919_10_gram24_run0Rows.map Grid.ofRows
private theorem box27919_10_gram24_run0_eq : (box27919_10_gram22_right.bind (run row27919Orientation.signs 20 0x732032a5a395a574a593a352a791a574a174a791a194527391739753945353413270547143717031)) = box27919_10_gram24_run0 := by decide +kernel

private theorem box27919_10_gram24_run : box27919_10_gram22_right.bind (run row27919Orientation.signs 20 0x732032a5a395a574a593a352a791a574a174a791a194527391739753945353413270547143717031) = box27919_10_gram24_run0 :=
  box27919_10_gram24_run0_eq

def box27919_10_gram24 : Tree 12 := .close 20 0x732032a5a395a574a593a352a791a574a174a791a194527391739753945353413270547143717031
private theorem box27919_10_gram24_checked : box27919_10_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram24_run (by decide +kernel)

def box27919_10_gram22 : Tree 12 := .split 2 0x94759753 1 7 (-103645249932293) box27919_10_gram23 box27919_10_gram24
private theorem box27919_10_gram22_checked : box27919_10_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram22_run box27919_10_gram22_left_eq box27919_10_gram22_right_eq box27919_10_gram23_checked box27919_10_gram24_checked

private def box27919_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram21_right.bind (run row27919Orientation.signs 3 0x857185418173))).map Grid.toRows)
private def box27919_10_gram25_run0 : Option (Grid 12) := box27919_10_gram25_run0Rows.map Grid.ofRows
private theorem box27919_10_gram25_run0_eq : (box27919_10_gram21_right.bind (run row27919Orientation.signs 3 0x857185418173)) = box27919_10_gram25_run0 := by decide +kernel

private theorem box27919_10_gram25_run : box27919_10_gram21_right.bind (run row27919Orientation.signs 3 0x857185418173) = box27919_10_gram25_run0 :=
  box27919_10_gram25_run0_eq

private def box27919_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram25_run0 0 0 1 7 (-103645249932293) false).map Grid.toRows)
private def box27919_10_gram25_left : Option (Grid 12) := box27919_10_gram25_leftRows.map Grid.ofRows
private theorem box27919_10_gram25_left_eq : splitChild? row27919Orientation.signs box27919_10_gram25_run0 0 0 1 7 (-103645249932293) false = box27919_10_gram25_left := by decide +kernel

private def box27919_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram25_run0 0 0 1 7 (-103645249932293) true).map Grid.toRows)
private def box27919_10_gram25_right : Option (Grid 12) := box27919_10_gram25_rightRows.map Grid.ofRows
private theorem box27919_10_gram25_right_eq : splitChild? row27919Orientation.signs box27919_10_gram25_run0 0 0 1 7 (-103645249932293) true = box27919_10_gram25_right := by decide +kernel

private def box27919_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram25_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a352a740a593a062a35253414031a590a253a062a031a395a2954375a394a574a274a174925342536052a791528792b6a1948573827391732173907350739753945353413270b287b7815471437182717031))).map Grid.toRows)
private def box27919_10_gram26_run0 : Option (Grid 12) := box27919_10_gram26_run0Rows.map Grid.ofRows
private theorem box27919_10_gram26_run0_eq : (box27919_10_gram25_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a352a740a593a062a35253414031a590a253a062a031a395a2954375a394a574a274a174925342536052a791528792b6a1948573827391732173907350739753945353413270b287b7815471437182717031)) = box27919_10_gram26_run0 := by decide +kernel

private def box27919_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram26_run0.bind (run row27919Orientation.signs 18 0x321021a992a532a5a395a574a174a793a593a352a740a593a062a35253414031a590a253))).map Grid.toRows)
private def box27919_10_gram26_run32 : Option (Grid 12) := box27919_10_gram26_run32Rows.map Grid.ofRows
private theorem box27919_10_gram26_run32_eq : (box27919_10_gram26_run0.bind (run row27919Orientation.signs 18 0x321021a992a532a5a395a574a174a793a593a352a740a593a062a35253414031a590a253)) = box27919_10_gram26_run32 := by decide +kernel

private theorem box27919_10_gram26_run : box27919_10_gram25_left.bind (run row27919Orientation.signs 50 0x321021a992a532a5a395a574a174a793a593a352a740a593a062a35253414031a590a253a062a031a395a2954375a394a574a274a174925342536052a791528792b6a1948573827391732173907350739753945353413270b287b7815471437182717031) = box27919_10_gram26_run32 :=
  run_from_eq row27919Orientation.signs 32 18 0x321021a992a532a5a395a574a174a793a593a352a740a593a062a35253414031a590a253a062a031a395a2954375a394a574a274a174925342536052a791528792b6a1948573827391732173907350739753945353413270b287b7815471437182717031 box27919_10_gram26_run0_eq (box27919_10_gram26_run32_eq)

def box27919_10_gram26 : Tree 12 := .close 50 0x321021a992a532a5a395a574a174a793a593a352a740a593a062a35253414031a590a253a062a031a395a2954375a394a574a274a174925342536052a791528792b6a1948573827391732173907350739753945353413270b287b7815471437182717031
private theorem box27919_10_gram26_checked : box27919_10_gram26.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram26_run (by decide +kernel)

private def box27919_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram25_right.bind (run row27919Orientation.signs 26 0x217552a4a593a253a3524231213032a5a395a574a593a352a791a574a174a791a194527391739753945353413270547143717031))).map Grid.toRows)
private def box27919_10_gram27_run0 : Option (Grid 12) := box27919_10_gram27_run0Rows.map Grid.ofRows
private theorem box27919_10_gram27_run0_eq : (box27919_10_gram25_right.bind (run row27919Orientation.signs 26 0x217552a4a593a253a3524231213032a5a395a574a593a352a791a574a174a791a194527391739753945353413270547143717031)) = box27919_10_gram27_run0 := by decide +kernel

private theorem box27919_10_gram27_run : box27919_10_gram25_right.bind (run row27919Orientation.signs 26 0x217552a4a593a253a3524231213032a5a395a574a593a352a791a574a174a791a194527391739753945353413270547143717031) = box27919_10_gram27_run0 :=
  box27919_10_gram27_run0_eq

def box27919_10_gram27 : Tree 12 := .close 26 0x217552a4a593a253a3524231213032a5a395a574a593a352a791a574a174a791a194527391739753945353413270547143717031
private theorem box27919_10_gram27_checked : box27919_10_gram27.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram27_run (by decide +kernel)

def box27919_10_gram25 : Tree 12 := .split 3 0x857185418173 1 7 (-103645249932293) box27919_10_gram26 box27919_10_gram27
private theorem box27919_10_gram25_checked : box27919_10_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram25_run box27919_10_gram25_left_eq box27919_10_gram25_right_eq box27919_10_gram26_checked box27919_10_gram27_checked

def box27919_10_gram21 : Tree 12 := .split 3 0x947597535471 3 7 (35871091317407) box27919_10_gram22 box27919_10_gram25
private theorem box27919_10_gram21_checked : box27919_10_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram21_run box27919_10_gram21_left_eq box27919_10_gram21_right_eq box27919_10_gram22_checked box27919_10_gram25_checked

private def box27919_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram20_right.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_10_gram28_run0 : Option (Grid 12) := box27919_10_gram28_run0Rows.map Grid.ofRows
private theorem box27919_10_gram28_run0_eq : (box27919_10_gram20_right.bind (run row27919Orientation.signs 1 0x5471)) = box27919_10_gram28_run0 := by decide +kernel

private theorem box27919_10_gram28_run : box27919_10_gram20_right.bind (run row27919Orientation.signs 1 0x5471) = box27919_10_gram28_run0 :=
  box27919_10_gram28_run0_eq

private def box27919_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram28_run0 0 0 3 7 (35871091317407) false).map Grid.toRows)
private def box27919_10_gram28_left : Option (Grid 12) := box27919_10_gram28_leftRows.map Grid.ofRows
private theorem box27919_10_gram28_left_eq : splitChild? row27919Orientation.signs box27919_10_gram28_run0 0 0 3 7 (35871091317407) false = box27919_10_gram28_left := by decide +kernel

private def box27919_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram28_run0 0 0 3 7 (35871091317407) true).map Grid.toRows)
private def box27919_10_gram28_right : Option (Grid 12) := box27919_10_gram28_rightRows.map Grid.ofRows
private theorem box27919_10_gram28_right_eq : splitChild? row27919Orientation.signs box27919_10_gram28_run0 0 0 3 7 (35871091317407) true = box27919_10_gram28_right := by decide +kernel

private theorem box27919_10_gram29_run : box27919_10_gram28_left.bind (run row27919Orientation.signs 0 0x0) = box27919_10_gram28_left :=
  run_from_zero row27919Orientation.signs 0 box27919_10_gram28_left

private def box27919_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram28_left 0 0 1 7 (-81005383912853) false).map Grid.toRows)
private def box27919_10_gram29_left : Option (Grid 12) := box27919_10_gram29_leftRows.map Grid.ofRows
private theorem box27919_10_gram29_left_eq : splitChild? row27919Orientation.signs box27919_10_gram28_left 0 0 1 7 (-81005383912853) false = box27919_10_gram29_left := by decide +kernel

private def box27919_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram28_left 0 0 1 7 (-81005383912853) true).map Grid.toRows)
private def box27919_10_gram29_right : Option (Grid 12) := box27919_10_gram29_rightRows.map Grid.ofRows
private theorem box27919_10_gram29_right_eq : splitChild? row27919Orientation.signs box27919_10_gram28_left 0 0 1 7 (-81005383912853) true = box27919_10_gram29_right := by decide +kernel

private def box27919_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram29_left.bind (run row27919Orientation.signs 23 0x6387763263b9b3529681b3756184987352739173975376536152b7818471534132706387a5748173547143717031))).map Grid.toRows)
private def box27919_10_gram30_run0 : Option (Grid 12) := box27919_10_gram30_run0Rows.map Grid.ofRows
private theorem box27919_10_gram30_run0_eq : (box27919_10_gram29_left.bind (run row27919Orientation.signs 23 0x6387763263b9b3529681b3756184987352739173975376536152b7818471534132706387a5748173547143717031)) = box27919_10_gram30_run0 := by decide +kernel

private theorem box27919_10_gram30_run : box27919_10_gram29_left.bind (run row27919Orientation.signs 23 0x6387763263b9b3529681b3756184987352739173975376536152b7818471534132706387a5748173547143717031) = box27919_10_gram30_run0 :=
  box27919_10_gram30_run0_eq

private def box27919_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram30_run0 0 0 3 7 (30138405090828) false).map Grid.toRows)
private def box27919_10_gram30_left : Option (Grid 12) := box27919_10_gram30_leftRows.map Grid.ofRows
private theorem box27919_10_gram30_left_eq : splitChild? row27919Orientation.signs box27919_10_gram30_run0 0 0 3 7 (30138405090828) false = box27919_10_gram30_left := by decide +kernel

private def box27919_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram30_run0 0 0 3 7 (30138405090828) true).map Grid.toRows)
private def box27919_10_gram30_right : Option (Grid 12) := box27919_10_gram30_rightRows.map Grid.ofRows
private theorem box27919_10_gram30_right_eq : splitChild? row27919Orientation.signs box27919_10_gram30_run0 0 0 3 7 (30138405090828) true = box27919_10_gram30_right := by decide +kernel

private def box27919_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram30_left.bind (run row27919Orientation.signs 32 0x732032b992a6a295a574a76492537632648163b9b28792a6a796a276b375967382735273617397537632b781327063b96387b375b78396738173763270313270))).map Grid.toRows)
private def box27919_10_gram31_run0 : Option (Grid 12) := box27919_10_gram31_run0Rows.map Grid.ofRows
private theorem box27919_10_gram31_run0_eq : (box27919_10_gram30_left.bind (run row27919Orientation.signs 32 0x732032b992a6a295a574a76492537632648163b9b28792a6a796a276b375967382735273617397537632b781327063b96387b375b78396738173763270313270)) = box27919_10_gram31_run0 := by decide +kernel

private theorem box27919_10_gram31_run : box27919_10_gram30_left.bind (run row27919Orientation.signs 32 0x732032b992a6a295a574a76492537632648163b9b28792a6a796a276b375967382735273617397537632b781327063b96387b375b78396738173763270313270) = box27919_10_gram31_run0 :=
  box27919_10_gram31_run0_eq

def box27919_10_gram31 : Tree 12 := .close 32 0x732032b992a6a295a574a76492537632648163b9b28792a6a796a276b375967382735273617397537632b781327063b96387b375b78396738173763270313270
private theorem box27919_10_gram31_checked : box27919_10_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram31_run (by decide +kernel)

private def box27919_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram30_right.bind (run row27919Orientation.signs 27 0x92a6a276a5629673657376326397763263976387a194b152763294316397967382735273917321739753763253413270817343717031))).map Grid.toRows)
private def box27919_10_gram32_run0 : Option (Grid 12) := box27919_10_gram32_run0Rows.map Grid.ofRows
private theorem box27919_10_gram32_run0_eq : (box27919_10_gram30_right.bind (run row27919Orientation.signs 27 0x92a6a276a5629673657376326397763263976387a194b152763294316397967382735273917321739753763253413270817343717031)) = box27919_10_gram32_run0 := by decide +kernel

private theorem box27919_10_gram32_run : box27919_10_gram30_right.bind (run row27919Orientation.signs 27 0x92a6a276a5629673657376326397763263976387a194b152763294316397967382735273917321739753763253413270817343717031) = box27919_10_gram32_run0 :=
  box27919_10_gram32_run0_eq

private def box27919_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram32_run0 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27919_10_gram32_left : Option (Grid 12) := box27919_10_gram32_leftRows.map Grid.ofRows
private theorem box27919_10_gram32_left_eq : splitChild? row27919Orientation.signs box27919_10_gram32_run0 0 0 1 7 (-86665350417713) false = box27919_10_gram32_left := by decide +kernel

private def box27919_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram32_run0 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27919_10_gram32_right : Option (Grid 12) := box27919_10_gram32_rightRows.map Grid.ofRows
private theorem box27919_10_gram32_right_eq : splitChild? row27919Orientation.signs box27919_10_gram32_run0 0 0 1 7 (-86665350417713) true = box27919_10_gram32_right := by decide +kernel

private def box27919_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram32_left.bind (run row27919Orientation.signs 16 0x732032b9b28792a6a295b375a574a793967397539253a352a791b78153717031))).map Grid.toRows)
private def box27919_10_gram33_run0 : Option (Grid 12) := box27919_10_gram33_run0Rows.map Grid.ofRows
private theorem box27919_10_gram33_run0_eq : (box27919_10_gram32_left.bind (run row27919Orientation.signs 16 0x732032b9b28792a6a295b375a574a793967397539253a352a791b78153717031)) = box27919_10_gram33_run0 := by decide +kernel

private theorem box27919_10_gram33_run : box27919_10_gram32_left.bind (run row27919Orientation.signs 16 0x732032b9b28792a6a295b375a574a793967397539253a352a791b78153717031) = box27919_10_gram33_run0 :=
  box27919_10_gram33_run0_eq

def box27919_10_gram33 : Tree 12 := .close 16 0x732032b9b28792a6a295b375a574a793967397539253a352a791b78153717031
private theorem box27919_10_gram33_checked : box27919_10_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram33_run (by decide +kernel)

private def box27919_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram32_right.bind (run row27919Orientation.signs 24 0x905353925092907295325341327092a6a295a574a793967352735073975392539053a352a79154715371437150717031))).map Grid.toRows)
private def box27919_10_gram34_run0 : Option (Grid 12) := box27919_10_gram34_run0Rows.map Grid.ofRows
private theorem box27919_10_gram34_run0_eq : (box27919_10_gram32_right.bind (run row27919Orientation.signs 24 0x905353925092907295325341327092a6a295a574a793967352735073975392539053a352a79154715371437150717031)) = box27919_10_gram34_run0 := by decide +kernel

private theorem box27919_10_gram34_run : box27919_10_gram32_right.bind (run row27919Orientation.signs 24 0x905353925092907295325341327092a6a295a574a793967352735073975392539053a352a79154715371437150717031) = box27919_10_gram34_run0 :=
  box27919_10_gram34_run0_eq

def box27919_10_gram34 : Tree 12 := .close 24 0x905353925092907295325341327092a6a295a574a793967352735073975392539053a352a79154715371437150717031
private theorem box27919_10_gram34_checked : box27919_10_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram34_run (by decide +kernel)

def box27919_10_gram32 : Tree 12 := .split 27 0x92a6a276a5629673657376326397763263976387a194b152763294316397967382735273917321739753763253413270817343717031 1 7 (-86665350417713) box27919_10_gram33 box27919_10_gram34
private theorem box27919_10_gram32_checked : box27919_10_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram32_run box27919_10_gram32_left_eq box27919_10_gram32_right_eq box27919_10_gram33_checked box27919_10_gram34_checked

def box27919_10_gram30 : Tree 12 := .split 23 0x6387763263b9b3529681b3756184987352739173975376536152b7818471534132706387a5748173547143717031 3 7 (30138405090828) box27919_10_gram31 box27919_10_gram32
private theorem box27919_10_gram30_checked : box27919_10_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram30_run box27919_10_gram30_left_eq box27919_10_gram30_right_eq box27919_10_gram31_checked box27919_10_gram32_checked

private def box27919_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram29_right.bind (run row27919Orientation.signs 32 0x6397763263979673763263b9b352b1529681768194506387b37561849873527391732173975390536152b7818471534150414031327081735471437150717031))).map Grid.toRows)
private def box27919_10_gram35_run0 : Option (Grid 12) := box27919_10_gram35_run0Rows.map Grid.ofRows
private theorem box27919_10_gram35_run0_eq : (box27919_10_gram29_right.bind (run row27919Orientation.signs 32 0x6397763263979673763263b9b352b1529681768194506387b37561849873527391732173975390536152b7818471534150414031327081735471437150717031)) = box27919_10_gram35_run0 := by decide +kernel

private theorem box27919_10_gram35_run : box27919_10_gram29_right.bind (run row27919Orientation.signs 32 0x6397763263979673763263b9b352b1529681768194506387b37561849873527391732173975390536152b7818471534150414031327081735471437150717031) = box27919_10_gram35_run0 :=
  box27919_10_gram35_run0_eq

private def box27919_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram35_run0 0 0 3 7 (30138405090828) false).map Grid.toRows)
private def box27919_10_gram35_left : Option (Grid 12) := box27919_10_gram35_leftRows.map Grid.ofRows
private theorem box27919_10_gram35_left_eq : splitChild? row27919Orientation.signs box27919_10_gram35_run0 0 0 3 7 (30138405090828) false = box27919_10_gram35_left := by decide +kernel

private def box27919_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram35_run0 0 0 3 7 (30138405090828) true).map Grid.toRows)
private def box27919_10_gram35_right : Option (Grid 12) := box27919_10_gram35_rightRows.map Grid.ofRows
private theorem box27919_10_gram35_right_eq : splitChild? row27919Orientation.signs box27919_10_gram35_run0 0 0 3 7 (30138405090828) true = box27919_10_gram35_right := by decide +kernel

private def box27919_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram35_left.bind (run row27919Orientation.signs 22 0x732032b9b28792a6a276b375967382737632a791b781327063b96387b375a194b78391738173975392537031))).map Grid.toRows)
private def box27919_10_gram36_run0 : Option (Grid 12) := box27919_10_gram36_run0Rows.map Grid.ofRows
private theorem box27919_10_gram36_run0_eq : (box27919_10_gram35_left.bind (run row27919Orientation.signs 22 0x732032b9b28792a6a276b375967382737632a791b781327063b96387b375a194b78391738173975392537031)) = box27919_10_gram36_run0 := by decide +kernel

private theorem box27919_10_gram36_run : box27919_10_gram35_left.bind (run row27919Orientation.signs 22 0x732032b9b28792a6a276b375967382737632a791b781327063b96387b375a194b78391738173975392537031) = box27919_10_gram36_run0 :=
  box27919_10_gram36_run0_eq

def box27919_10_gram36 : Tree 12 := .close 22 0x732032b9b28792a6a276b375967382737632a791b781327063b96387b375a194b78391738173975392537031
private theorem box27919_10_gram36_checked : box27919_10_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram36_run (by decide +kernel)

private def box27919_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram35_right.bind (run row27919Orientation.signs 32 0x3210219792a532a5a395a295a574a764a7939173a592a352973276326481639792a6a276a574967361732173975392537632a7915341327063976387a194917381739753763243717031))).map Grid.toRows)
private def box27919_10_gram37_run0 : Option (Grid 12) := box27919_10_gram37_run0Rows.map Grid.ofRows
private theorem box27919_10_gram37_run0_eq : (box27919_10_gram35_right.bind (run row27919Orientation.signs 32 0x3210219792a532a5a395a295a574a764a7939173a592a352973276326481639792a6a276a574967361732173975392537632a7915341327063976387a194917381739753763243717031)) = box27919_10_gram37_run0 := by decide +kernel

private def box27919_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram37_run0.bind (run row27919Orientation.signs 5 0x3210219792a532a5a395))).map Grid.toRows)
private def box27919_10_gram37_run32 : Option (Grid 12) := box27919_10_gram37_run32Rows.map Grid.ofRows
private theorem box27919_10_gram37_run32_eq : (box27919_10_gram37_run0.bind (run row27919Orientation.signs 5 0x3210219792a532a5a395)) = box27919_10_gram37_run32 := by decide +kernel

private theorem box27919_10_gram37_run : box27919_10_gram35_right.bind (run row27919Orientation.signs 37 0x3210219792a532a5a395a295a574a764a7939173a592a352973276326481639792a6a276a574967361732173975392537632a7915341327063976387a194917381739753763243717031) = box27919_10_gram37_run32 :=
  run_from_eq row27919Orientation.signs 32 5 0x3210219792a532a5a395a295a574a764a7939173a592a352973276326481639792a6a276a574967361732173975392537632a7915341327063976387a194917381739753763243717031 box27919_10_gram37_run0_eq (box27919_10_gram37_run32_eq)

def box27919_10_gram37 : Tree 12 := .close 37 0x3210219792a532a5a395a295a574a764a7939173a592a352973276326481639792a6a276a574967361732173975392537632a7915341327063976387a194917381739753763243717031
private theorem box27919_10_gram37_checked : box27919_10_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram37_run (by decide +kernel)

def box27919_10_gram35 : Tree 12 := .split 32 0x6397763263979673763263b9b352b1529681768194506387b37561849873527391732173975390536152b7818471534150414031327081735471437150717031 3 7 (30138405090828) box27919_10_gram36 box27919_10_gram37
private theorem box27919_10_gram35_checked : box27919_10_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram35_run box27919_10_gram35_left_eq box27919_10_gram35_right_eq box27919_10_gram36_checked box27919_10_gram37_checked

def box27919_10_gram29 : Tree 12 := .split 0 0x0 1 7 (-81005383912853) box27919_10_gram30 box27919_10_gram35
private theorem box27919_10_gram29_checked : box27919_10_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram29_run box27919_10_gram29_left_eq box27919_10_gram29_right_eq box27919_10_gram30_checked box27919_10_gram35_checked

private def box27919_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram28_right.bind (run row27919Orientation.signs 4 0x8541947581739753))).map Grid.toRows)
private def box27919_10_gram38_run0 : Option (Grid 12) := box27919_10_gram38_run0Rows.map Grid.ofRows
private theorem box27919_10_gram38_run0_eq : (box27919_10_gram28_right.bind (run row27919Orientation.signs 4 0x8541947581739753)) = box27919_10_gram38_run0 := by decide +kernel

private theorem box27919_10_gram38_run : box27919_10_gram28_right.bind (run row27919Orientation.signs 4 0x8541947581739753) = box27919_10_gram38_run0 :=
  box27919_10_gram38_run0_eq

private def box27919_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram38_run0 0 0 1 7 (-81005383912853) false).map Grid.toRows)
private def box27919_10_gram38_left : Option (Grid 12) := box27919_10_gram38_leftRows.map Grid.ofRows
private theorem box27919_10_gram38_left_eq : splitChild? row27919Orientation.signs box27919_10_gram38_run0 0 0 1 7 (-81005383912853) false = box27919_10_gram38_left := by decide +kernel

private def box27919_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram38_run0 0 0 1 7 (-81005383912853) true).map Grid.toRows)
private def box27919_10_gram38_right : Option (Grid 12) := box27919_10_gram38_rightRows.map Grid.ofRows
private theorem box27919_10_gram38_right_eq : splitChild? row27919Orientation.signs box27919_10_gram38_run0 0 0 1 7 (-81005383912853) true = box27919_10_gram38_right := by decide +kernel

private def box27919_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram38_left.bind (run row27919Orientation.signs 6 0x615253418571547143717031))).map Grid.toRows)
private def box27919_10_gram39_run0 : Option (Grid 12) := box27919_10_gram39_run0Rows.map Grid.ofRows
private theorem box27919_10_gram39_run0_eq : (box27919_10_gram38_left.bind (run row27919Orientation.signs 6 0x615253418571547143717031)) = box27919_10_gram39_run0 := by decide +kernel

private theorem box27919_10_gram39_run : box27919_10_gram38_left.bind (run row27919Orientation.signs 6 0x615253418571547143717031) = box27919_10_gram39_run0 :=
  box27919_10_gram39_run0_eq

private def box27919_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram39_run0 0 0 3 7 (41603777543986) false).map Grid.toRows)
private def box27919_10_gram39_left : Option (Grid 12) := box27919_10_gram39_leftRows.map Grid.ofRows
private theorem box27919_10_gram39_left_eq : splitChild? row27919Orientation.signs box27919_10_gram39_run0 0 0 3 7 (41603777543986) false = box27919_10_gram39_left := by decide +kernel

private def box27919_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram39_run0 0 0 3 7 (41603777543986) true).map Grid.toRows)
private def box27919_10_gram39_right : Option (Grid 12) := box27919_10_gram39_rightRows.map Grid.ofRows
private theorem box27919_10_gram39_right_eq : splitChild? row27919Orientation.signs box27919_10_gram39_run0 0 0 3 7 (41603777543986) true = box27919_10_gram39_right := by decide +kernel

private def box27919_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram39_left.bind (run row27919Orientation.signs 32 0x61736397763263706397607360b276326397b08496737632423163b9b3876387b285b475a194b352968176818471943140313270b78561849873857384738273527391738173217380739753437170313270))).map Grid.toRows)
private def box27919_10_gram40_run0 : Option (Grid 12) := box27919_10_gram40_run0Rows.map Grid.ofRows
private theorem box27919_10_gram40_run0_eq : (box27919_10_gram39_left.bind (run row27919Orientation.signs 32 0x61736397763263706397607360b276326397b08496737632423163b9b3876387b285b475a194b352968176818471943140313270b78561849873857384738273527391738173217380739753437170313270)) = box27919_10_gram40_run0 := by decide +kernel

private def box27919_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram40_run0.bind (run row27919Orientation.signs 9 0x61736397763263706397607360b276326397))).map Grid.toRows)
private def box27919_10_gram40_run32 : Option (Grid 12) := box27919_10_gram40_run32Rows.map Grid.ofRows
private theorem box27919_10_gram40_run32_eq : (box27919_10_gram40_run0.bind (run row27919Orientation.signs 9 0x61736397763263706397607360b276326397)) = box27919_10_gram40_run32 := by decide +kernel

private theorem box27919_10_gram40_run : box27919_10_gram39_left.bind (run row27919Orientation.signs 41 0x61736397763263706397607360b276326397b08496737632423163b9b3876387b285b475a194b352968176818471943140313270b78561849873857384738273527391738173217380739753437170313270) = box27919_10_gram40_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0x61736397763263706397607360b276326397b08496737632423163b9b3876387b285b475a194b352968176818471943140313270b78561849873857384738273527391738173217380739753437170313270 box27919_10_gram40_run0_eq (box27919_10_gram40_run32_eq)

private def box27919_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram40_run32 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27919_10_gram40_left : Option (Grid 12) := box27919_10_gram40_leftRows.map Grid.ofRows
private theorem box27919_10_gram40_left_eq : splitChild? row27919Orientation.signs box27919_10_gram40_run32 0 0 1 7 (-86665350417713) false = box27919_10_gram40_left := by decide +kernel

private def box27919_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram40_run32 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27919_10_gram40_right : Option (Grid 12) := box27919_10_gram40_rightRows.map Grid.ofRows
private theorem box27919_10_gram40_right_eq : splitChild? row27919Orientation.signs box27919_10_gram40_run32 0 0 1 7 (-86665350417713) true = box27919_10_gram40_right := by decide +kernel

private def box27919_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram40_left.bind (run row27919Orientation.signs 25 0x50a4a054a5935073a053a543a062a352a2915341327092a6a276a194a57421736073507394539253a7915471537143717031))).map Grid.toRows)
private def box27919_10_gram41_run0 : Option (Grid 12) := box27919_10_gram41_run0Rows.map Grid.ofRows
private theorem box27919_10_gram41_run0_eq : (box27919_10_gram40_left.bind (run row27919Orientation.signs 25 0x50a4a054a5935073a053a543a062a352a2915341327092a6a276a194a57421736073507394539253a7915471537143717031)) = box27919_10_gram41_run0 := by decide +kernel

private theorem box27919_10_gram41_run : box27919_10_gram40_left.bind (run row27919Orientation.signs 25 0x50a4a054a5935073a053a543a062a352a2915341327092a6a276a194a57421736073507394539253a7915471537143717031) = box27919_10_gram41_run0 :=
  box27919_10_gram41_run0_eq

def box27919_10_gram41 : Tree 12 := .close 25 0x50a4a054a5935073a053a543a062a352a2915341327092a6a276a194a57421736073507394539253a7915471537143717031
private theorem box27919_10_gram41_checked : box27919_10_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram41_run (by decide +kernel)

private def box27919_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram40_right.bind (run row27919Orientation.signs 32 0x20a5a09550a4a084a874a574a274a764a754a793a59352739073a863a053a062a35297327632a2916481847153415041403142703270639792a6a276a194a574a7649673527391738173617321738073607350739753945392537632a79164815471537143717031))).map Grid.toRows)
private def box27919_10_gram42_run0 : Option (Grid 12) := box27919_10_gram42_run0Rows.map Grid.ofRows
private theorem box27919_10_gram42_run0_eq : (box27919_10_gram40_right.bind (run row27919Orientation.signs 32 0x20a5a09550a4a084a874a574a274a764a754a793a59352739073a863a053a062a35297327632a2916481847153415041403142703270639792a6a276a194a574a7649673527391738173617321738073607350739753945392537632a79164815471537143717031)) = box27919_10_gram42_run0 := by decide +kernel

private def box27919_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram42_run0.bind (run row27919Orientation.signs 20 0x20a5a09550a4a084a874a574a274a764a754a793a59352739073a863a053a062a35297327632a291))).map Grid.toRows)
private def box27919_10_gram42_run32 : Option (Grid 12) := box27919_10_gram42_run32Rows.map Grid.ofRows
private theorem box27919_10_gram42_run32_eq : (box27919_10_gram42_run0.bind (run row27919Orientation.signs 20 0x20a5a09550a4a084a874a574a274a764a754a793a59352739073a863a053a062a35297327632a291)) = box27919_10_gram42_run32 := by decide +kernel

private theorem box27919_10_gram42_run : box27919_10_gram40_right.bind (run row27919Orientation.signs 52 0x20a5a09550a4a084a874a574a274a764a754a793a59352739073a863a053a062a35297327632a2916481847153415041403142703270639792a6a276a194a574a7649673527391738173617321738073607350739753945392537632a79164815471537143717031) = box27919_10_gram42_run32 :=
  run_from_eq row27919Orientation.signs 32 20 0x20a5a09550a4a084a874a574a274a764a754a793a59352739073a863a053a062a35297327632a2916481847153415041403142703270639792a6a276a194a574a7649673527391738173617321738073607350739753945392537632a79164815471537143717031 box27919_10_gram42_run0_eq (box27919_10_gram42_run32_eq)

def box27919_10_gram42 : Tree 12 := .close 52 0x20a5a09550a4a084a874a574a274a764a754a793a59352739073a863a053a062a35297327632a2916481847153415041403142703270639792a6a276a194a574a7649673527391738173617321738073607350739753945392537632a79164815471537143717031
private theorem box27919_10_gram42_checked : box27919_10_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram42_run (by decide +kernel)

def box27919_10_gram40 : Tree 12 := .split 41 0x61736397763263706397607360b276326397b08496737632423163b9b3876387b285b475a194b352968176818471943140313270b78561849873857384738273527391738173217380739753437170313270 1 7 (-86665350417713) box27919_10_gram41 box27919_10_gram42
private theorem box27919_10_gram40_checked : box27919_10_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram40_run box27919_10_gram40_left_eq box27919_10_gram40_right_eq box27919_10_gram41_checked box27919_10_gram42_checked

private def box27919_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram39_right.bind (run row27919Orientation.signs 7 0xa194917397539453534143713270))).map Grid.toRows)
private def box27919_10_gram43_run0 : Option (Grid 12) := box27919_10_gram43_run0Rows.map Grid.ofRows
private theorem box27919_10_gram43_run0_eq : (box27919_10_gram39_right.bind (run row27919Orientation.signs 7 0xa194917397539453534143713270)) = box27919_10_gram43_run0 := by decide +kernel

private theorem box27919_10_gram43_run : box27919_10_gram39_right.bind (run row27919Orientation.signs 7 0xa194917397539453534143713270) = box27919_10_gram43_run0 :=
  box27919_10_gram43_run0_eq

private def box27919_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram43_run0 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27919_10_gram43_left : Option (Grid 12) := box27919_10_gram43_leftRows.map Grid.ofRows
private theorem box27919_10_gram43_left_eq : splitChild? row27919Orientation.signs box27919_10_gram43_run0 0 0 1 7 (-86665350417713) false = box27919_10_gram43_left := by decide +kernel

private def box27919_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram43_run0 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27919_10_gram43_right : Option (Grid 12) := box27919_10_gram43_rightRows.map Grid.ofRows
private theorem box27919_10_gram43_right_eq : splitChild? row27919Orientation.signs box27919_10_gram43_run0 0 0 1 7 (-86665350417713) true = box27919_10_gram43_right := by decide +kernel

private def box27919_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram43_left.bind (run row27919Orientation.signs 14 0x32a5a395a574a793a593a35253413270a5745273a791547143717031))).map Grid.toRows)
private def box27919_10_gram44_run0 : Option (Grid 12) := box27919_10_gram44_run0Rows.map Grid.ofRows
private theorem box27919_10_gram44_run0_eq : (box27919_10_gram43_left.bind (run row27919Orientation.signs 14 0x32a5a395a574a793a593a35253413270a5745273a791547143717031)) = box27919_10_gram44_run0 := by decide +kernel

private theorem box27919_10_gram44_run : box27919_10_gram43_left.bind (run row27919Orientation.signs 14 0x32a5a395a574a793a593a35253413270a5745273a791547143717031) = box27919_10_gram44_run0 :=
  box27919_10_gram44_run0_eq

def box27919_10_gram44 : Tree 12 := .close 14 0x32a5a395a574a793a593a35253413270a5745273a791547143717031
private theorem box27919_10_gram44_checked : box27919_10_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram44_run (by decide +kernel)

private def box27919_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram43_right.bind (run row27919Orientation.signs 15 0x32a5a395a574a793a5935273a35253413270a5745273a791547143717031))).map Grid.toRows)
private def box27919_10_gram45_run0 : Option (Grid 12) := box27919_10_gram45_run0Rows.map Grid.ofRows
private theorem box27919_10_gram45_run0_eq : (box27919_10_gram43_right.bind (run row27919Orientation.signs 15 0x32a5a395a574a793a5935273a35253413270a5745273a791547143717031)) = box27919_10_gram45_run0 := by decide +kernel

private theorem box27919_10_gram45_run : box27919_10_gram43_right.bind (run row27919Orientation.signs 15 0x32a5a395a574a793a5935273a35253413270a5745273a791547143717031) = box27919_10_gram45_run0 :=
  box27919_10_gram45_run0_eq

def box27919_10_gram45 : Tree 12 := .close 15 0x32a5a395a574a793a5935273a35253413270a5745273a791547143717031
private theorem box27919_10_gram45_checked : box27919_10_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram45_run (by decide +kernel)

def box27919_10_gram43 : Tree 12 := .split 7 0xa194917397539453534143713270 1 7 (-86665350417713) box27919_10_gram44 box27919_10_gram45
private theorem box27919_10_gram43_checked : box27919_10_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram43_run box27919_10_gram43_left_eq box27919_10_gram43_right_eq box27919_10_gram44_checked box27919_10_gram45_checked

def box27919_10_gram39 : Tree 12 := .split 6 0x615253418571547143717031 3 7 (41603777543986) box27919_10_gram40 box27919_10_gram43
private theorem box27919_10_gram39_checked : box27919_10_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram39_run box27919_10_gram39_left_eq box27919_10_gram39_right_eq box27919_10_gram40_checked box27919_10_gram43_checked

private def box27919_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram38_right.bind (run row27919Orientation.signs 10 0x9053615253415041403185715471437150717031))).map Grid.toRows)
private def box27919_10_gram46_run0 : Option (Grid 12) := box27919_10_gram46_run0Rows.map Grid.ofRows
private theorem box27919_10_gram46_run0_eq : (box27919_10_gram38_right.bind (run row27919Orientation.signs 10 0x9053615253415041403185715471437150717031)) = box27919_10_gram46_run0 := by decide +kernel

private theorem box27919_10_gram46_run : box27919_10_gram38_right.bind (run row27919Orientation.signs 10 0x9053615253415041403185715471437150717031) = box27919_10_gram46_run0 :=
  box27919_10_gram46_run0_eq

private def box27919_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram46_run0 0 0 3 7 (41603777543986) false).map Grid.toRows)
private def box27919_10_gram46_left : Option (Grid 12) := box27919_10_gram46_leftRows.map Grid.ofRows
private theorem box27919_10_gram46_left_eq : splitChild? row27919Orientation.signs box27919_10_gram46_run0 0 0 3 7 (41603777543986) false = box27919_10_gram46_left := by decide +kernel

private def box27919_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram46_run0 0 0 3 7 (41603777543986) true).map Grid.toRows)
private def box27919_10_gram46_right : Option (Grid 12) := box27919_10_gram46_rightRows.map Grid.ofRows
private theorem box27919_10_gram46_right_eq : splitChild? row27919Orientation.signs box27919_10_gram46_run0 0 0 3 7 (41603777543986) true = box27919_10_gram46_right := by decide +kernel

private def box27919_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram46_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a764a793a593a3527632648163a9a395a295a574a274a79396736173a35276326397a57496737632a79163b9b387b785a19452739173975392537652b35296815341327094504250638461849873857352739173817350739753437170313270))).map Grid.toRows)
private def box27919_10_gram47_run0 : Option (Grid 12) := box27919_10_gram47_run0Rows.map Grid.ofRows
private theorem box27919_10_gram47_run0_eq : (box27919_10_gram46_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a764a793a593a3527632648163a9a395a295a574a274a79396736173a35276326397a57496737632a79163b9b387b785a19452739173975392537652b35296815341327094504250638461849873857352739173817350739753437170313270)) = box27919_10_gram47_run0 := by decide +kernel

private def box27919_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram47_run0.bind (run row27919Orientation.signs 19 0x32a5a395a574a764a793a593a3527632648163a9a395a295a574a274a79396736173a3527632))).map Grid.toRows)
private def box27919_10_gram47_run32 : Option (Grid 12) := box27919_10_gram47_run32Rows.map Grid.ofRows
private theorem box27919_10_gram47_run32_eq : (box27919_10_gram47_run0.bind (run row27919Orientation.signs 19 0x32a5a395a574a764a793a593a3527632648163a9a395a295a574a274a79396736173a3527632)) = box27919_10_gram47_run32 := by decide +kernel

private theorem box27919_10_gram47_run : box27919_10_gram46_left.bind (run row27919Orientation.signs 51 0x32a5a395a574a764a793a593a3527632648163a9a395a295a574a274a79396736173a35276326397a57496737632a79163b9b387b785a19452739173975392537652b35296815341327094504250638461849873857352739173817350739753437170313270) = box27919_10_gram47_run32 :=
  run_from_eq row27919Orientation.signs 32 19 0x32a5a395a574a764a793a593a3527632648163a9a395a295a574a274a79396736173a35276326397a57496737632a79163b9b387b785a19452739173975392537652b35296815341327094504250638461849873857352739173817350739753437170313270 box27919_10_gram47_run0_eq (box27919_10_gram47_run32_eq)

def box27919_10_gram47 : Tree 12 := .close 51 0x32a5a395a574a764a793a593a3527632648163a9a395a295a574a274a79396736173a35276326397a57496737632a79163b9b387b785a19452739173975392537652b35296815341327094504250638461849873857352739173817350739753437170313270
private theorem box27919_10_gram47_checked : box27919_10_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram47_run (by decide +kernel)

private def box27919_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram46_right.bind (run row27919Orientation.signs 32 0x3120219792a532a5a395a574a764a793a5939173a352973276326481639792a6a276a574a79396736173a35276326397a276a5747632a79163b9a19496737632945063b9b387b78590839873857352739173507398539753925363727652b3529681987153415041403132706184857352739173817380739753437170313270))).map Grid.toRows)
private def box27919_10_gram48_run0 : Option (Grid 12) := box27919_10_gram48_run0Rows.map Grid.ofRows
private theorem box27919_10_gram48_run0_eq : (box27919_10_gram46_right.bind (run row27919Orientation.signs 32 0x3120219792a532a5a395a574a764a793a5939173a352973276326481639792a6a276a574a79396736173a35276326397a276a5747632a79163b9a19496737632945063b9b387b78590839873857352739173507398539753925363727652b3529681987153415041403132706184857352739173817380739753437170313270)) = box27919_10_gram48_run0 := by decide +kernel

private def box27919_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram48_run0.bind (run row27919Orientation.signs 32 0x3120219792a532a5a395a574a764a793a5939173a352973276326481639792a6a276a574a79396736173a35276326397a276a5747632a79163b9a19496737632))).map Grid.toRows)
private def box27919_10_gram48_run32 : Option (Grid 12) := box27919_10_gram48_run32Rows.map Grid.ofRows
private theorem box27919_10_gram48_run32_eq : (box27919_10_gram48_run0.bind (run row27919Orientation.signs 32 0x3120219792a532a5a395a574a764a793a5939173a352973276326481639792a6a276a574a79396736173a35276326397a276a5747632a79163b9a19496737632)) = box27919_10_gram48_run32 := by decide +kernel

private theorem box27919_10_gram48_run : box27919_10_gram46_right.bind (run row27919Orientation.signs 64 0x3120219792a532a5a395a574a764a793a5939173a352973276326481639792a6a276a574a79396736173a35276326397a276a5747632a79163b9a19496737632945063b9b387b78590839873857352739173507398539753925363727652b3529681987153415041403132706184857352739173817380739753437170313270) = box27919_10_gram48_run32 :=
  run_from_eq row27919Orientation.signs 32 32 0x3120219792a532a5a395a574a764a793a5939173a352973276326481639792a6a276a574a79396736173a35276326397a276a5747632a79163b9a19496737632945063b9b387b78590839873857352739173507398539753925363727652b3529681987153415041403132706184857352739173817380739753437170313270 box27919_10_gram48_run0_eq (box27919_10_gram48_run32_eq)

def box27919_10_gram48 : Tree 12 := .close 64 0x3120219792a532a5a395a574a764a793a5939173a352973276326481639792a6a276a574a79396736173a35276326397a276a5747632a79163b9a19496737632945063b9b387b78590839873857352739173507398539753925363727652b3529681987153415041403132706184857352739173817380739753437170313270
private theorem box27919_10_gram48_checked : box27919_10_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram48_run (by decide +kernel)

def box27919_10_gram46 : Tree 12 := .split 10 0x9053615253415041403185715471437150717031 3 7 (41603777543986) box27919_10_gram47 box27919_10_gram48
private theorem box27919_10_gram46_checked : box27919_10_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram46_run box27919_10_gram46_left_eq box27919_10_gram46_right_eq box27919_10_gram47_checked box27919_10_gram48_checked

def box27919_10_gram38 : Tree 12 := .split 4 0x8541947581739753 1 7 (-81005383912853) box27919_10_gram39 box27919_10_gram46
private theorem box27919_10_gram38_checked : box27919_10_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram38_run box27919_10_gram38_left_eq box27919_10_gram38_right_eq box27919_10_gram39_checked box27919_10_gram46_checked

def box27919_10_gram28 : Tree 12 := .split 1 0x5471 3 7 (35871091317407) box27919_10_gram29 box27919_10_gram38
private theorem box27919_10_gram28_checked : box27919_10_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram28_run box27919_10_gram28_left_eq box27919_10_gram28_right_eq box27919_10_gram29_checked box27919_10_gram38_checked

def box27919_10_gram20 : Tree 12 := .split 2 0x43759783 1 7 (-92325316922573) box27919_10_gram21 box27919_10_gram28
theorem box27919_10_gram20_checked : box27919_10_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram20_run box27919_10_gram20_left_eq box27919_10_gram20_right_eq box27919_10_gram21_checked box27919_10_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
