module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.Bounds

/-! # Gram checks for row 27919 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27919_0_gram26_run : box27919_0_gram25_left.bind (run row27919Orientation.signs 0 0x0) = box27919_0_gram25_left :=
  run_from_zero row27919Orientation.signs 0 box27919_0_gram25_left

private def box27919_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram25_left 0 0 3 7 (61246738316794) false).map Grid.toRows)
private def box27919_0_gram26_left : Option (Grid 12) := box27919_0_gram26_leftRows.map Grid.ofRows
private theorem box27919_0_gram26_left_eq : splitChild? row27919Orientation.signs box27919_0_gram25_left 0 0 3 7 (61246738316794) false = box27919_0_gram26_left := by decide +kernel

private def box27919_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram25_left 0 0 3 7 (61246738316794) true).map Grid.toRows)
private def box27919_0_gram26_right : Option (Grid 12) := box27919_0_gram26_rightRows.map Grid.ofRows
private theorem box27919_0_gram26_right_eq : splitChild? row27919Orientation.signs box27919_0_gram25_left 0 0 3 7 (61246738316794) true = box27919_0_gram26_right := by decide +kernel

private def box27919_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram26_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_0_gram27_run0 : Option (Grid 12) := box27919_0_gram27_run0Rows.map Grid.ofRows
private theorem box27919_0_gram27_run0_eq : (box27919_0_gram26_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_0_gram27_run0 := by decide +kernel

private theorem box27919_0_gram27_run : box27919_0_gram26_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_0_gram27_run0 :=
  box27919_0_gram27_run0_eq

private def box27919_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram27_run0 0 0 1 7 (-85065168438236) false).map Grid.toRows)
private def box27919_0_gram27_left : Option (Grid 12) := box27919_0_gram27_leftRows.map Grid.ofRows
private theorem box27919_0_gram27_left_eq : splitChild? row27919Orientation.signs box27919_0_gram27_run0 0 0 1 7 (-85065168438236) false = box27919_0_gram27_left := by decide +kernel

private def box27919_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram27_run0 0 0 1 7 (-85065168438236) true).map Grid.toRows)
private def box27919_0_gram27_right : Option (Grid 12) := box27919_0_gram27_rightRows.map Grid.ofRows
private theorem box27919_0_gram27_right_eq : splitChild? row27919Orientation.signs box27919_0_gram27_run0 0 0 1 7 (-85065168438236) true = box27919_0_gram27_right := by decide +kernel

private def box27919_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram27_left.bind (run row27919Orientation.signs 3 0x945043755471))).map Grid.toRows)
private def box27919_0_gram28_run0 : Option (Grid 12) := box27919_0_gram28_run0Rows.map Grid.ofRows
private theorem box27919_0_gram28_run0_eq : (box27919_0_gram27_left.bind (run row27919Orientation.signs 3 0x945043755471)) = box27919_0_gram28_run0 := by decide +kernel

private theorem box27919_0_gram28_run : box27919_0_gram27_left.bind (run row27919Orientation.signs 3 0x945043755471) = box27919_0_gram28_run0 :=
  box27919_0_gram28_run0_eq

private def box27919_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram28_run0 0 0 3 7 (37428308195352) false).map Grid.toRows)
private def box27919_0_gram28_left : Option (Grid 12) := box27919_0_gram28_leftRows.map Grid.ofRows
private theorem box27919_0_gram28_left_eq : splitChild? row27919Orientation.signs box27919_0_gram28_run0 0 0 3 7 (37428308195352) false = box27919_0_gram28_left := by decide +kernel

private def box27919_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram28_run0 0 0 3 7 (37428308195352) true).map Grid.toRows)
private def box27919_0_gram28_right : Option (Grid 12) := box27919_0_gram28_rightRows.map Grid.ofRows
private theorem box27919_0_gram28_right_eq : splitChild? row27919Orientation.signs box27919_0_gram28_run0 0 0 3 7 (37428308195352) true = box27919_0_gram28_right := by decide +kernel

private theorem box27919_0_gram29_run : box27919_0_gram28_left.bind (run row27919Orientation.signs 0 0x0) = box27919_0_gram28_left :=
  run_from_zero row27919Orientation.signs 0 box27919_0_gram28_left

private def box27919_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram28_left 0 0 1 7 (-96974383498957) false).map Grid.toRows)
private def box27919_0_gram29_left : Option (Grid 12) := box27919_0_gram29_leftRows.map Grid.ofRows
private theorem box27919_0_gram29_left_eq : splitChild? row27919Orientation.signs box27919_0_gram28_left 0 0 1 7 (-96974383498957) false = box27919_0_gram29_left := by decide +kernel

private def box27919_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram28_left 0 0 1 7 (-96974383498957) true).map Grid.toRows)
private def box27919_0_gram29_right : Option (Grid 12) := box27919_0_gram29_rightRows.map Grid.ofRows
private theorem box27919_0_gram29_right_eq : splitChild? row27919Orientation.signs box27919_0_gram28_left 0 0 1 7 (-96974383498957) true = box27919_0_gram29_right := by decide +kernel

private def box27919_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram29_left.bind (run row27919Orientation.signs 26 0x92a5a295a574a2749253a7914251974092b6b286a194827352739173217397539453905353415041403132709143547143717031))).map Grid.toRows)
private def box27919_0_gram30_run0 : Option (Grid 12) := box27919_0_gram30_run0Rows.map Grid.ofRows
private theorem box27919_0_gram30_run0_eq : (box27919_0_gram29_left.bind (run row27919Orientation.signs 26 0x92a5a295a574a2749253a7914251974092b6b286a194827352739173217397539453905353415041403132709143547143717031)) = box27919_0_gram30_run0 := by decide +kernel

private theorem box27919_0_gram30_run : box27919_0_gram29_left.bind (run row27919Orientation.signs 26 0x92a5a295a574a2749253a7914251974092b6b286a194827352739173217397539453905353415041403132709143547143717031) = box27919_0_gram30_run0 :=
  box27919_0_gram30_run0_eq

def box27919_0_gram30 : Tree 12 := .close 26 0x92a5a295a574a2749253a7914251974092b6b286a194827352739173217397539453905353415041403132709143547143717031
private theorem box27919_0_gram30_checked : box27919_0_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram29_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram30_run (by decide +kernel)

private def box27919_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram29_right.bind (run row27919Orientation.signs 11 0x32505273945090535341504140313270547143717031))).map Grid.toRows)
private def box27919_0_gram31_run0 : Option (Grid 12) := box27919_0_gram31_run0Rows.map Grid.ofRows
private theorem box27919_0_gram31_run0_eq : (box27919_0_gram29_right.bind (run row27919Orientation.signs 11 0x32505273945090535341504140313270547143717031)) = box27919_0_gram31_run0 := by decide +kernel

private theorem box27919_0_gram31_run : box27919_0_gram29_right.bind (run row27919Orientation.signs 11 0x32505273945090535341504140313270547143717031) = box27919_0_gram31_run0 :=
  box27919_0_gram31_run0_eq

private def box27919_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram31_run0 0 0 3 7 (25519093134631) false).map Grid.toRows)
private def box27919_0_gram31_left : Option (Grid 12) := box27919_0_gram31_leftRows.map Grid.ofRows
private theorem box27919_0_gram31_left_eq : splitChild? row27919Orientation.signs box27919_0_gram31_run0 0 0 3 7 (25519093134631) false = box27919_0_gram31_left := by decide +kernel

private def box27919_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram31_run0 0 0 3 7 (25519093134631) true).map Grid.toRows)
private def box27919_0_gram31_right : Option (Grid 12) := box27919_0_gram31_rightRows.map Grid.ofRows
private theorem box27919_0_gram31_right_eq : splitChild? row27919Orientation.signs box27919_0_gram31_run0 0 0 3 7 (25519093134631) true = box27919_0_gram31_right := by decide +kernel

private def box27919_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram31_left.bind (run row27919Orientation.signs 18 0xa295a574a593a5739253a352a791a541325092b6b286a194827352739173507397537031))).map Grid.toRows)
private def box27919_0_gram32_run0 : Option (Grid 12) := box27919_0_gram32_run0Rows.map Grid.ofRows
private theorem box27919_0_gram32_run0_eq : (box27919_0_gram31_left.bind (run row27919Orientation.signs 18 0xa295a574a593a5739253a352a791a541325092b6b286a194827352739173507397537031)) = box27919_0_gram32_run0 := by decide +kernel

private theorem box27919_0_gram32_run : box27919_0_gram31_left.bind (run row27919Orientation.signs 18 0xa295a574a593a5739253a352a791a541325092b6b286a194827352739173507397537031) = box27919_0_gram32_run0 :=
  box27919_0_gram32_run0_eq

def box27919_0_gram32 : Tree 12 := .close 18 0xa295a574a593a5739253a352a791a541325092b6b286a194827352739173507397537031
private theorem box27919_0_gram32_checked : box27919_0_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram32_run (by decide +kernel)

private def box27919_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram31_right.bind (run row27919Orientation.signs 28 0xa29592a4a574a274a754a793a593a573527397539253a352a791a5415341423132704250a394a19452739173217350739753537143717031))).map Grid.toRows)
private def box27919_0_gram33_run0 : Option (Grid 12) := box27919_0_gram33_run0Rows.map Grid.ofRows
private theorem box27919_0_gram33_run0_eq : (box27919_0_gram31_right.bind (run row27919Orientation.signs 28 0xa29592a4a574a274a754a793a593a573527397539253a352a791a5415341423132704250a394a19452739173217350739753537143717031)) = box27919_0_gram33_run0 := by decide +kernel

private theorem box27919_0_gram33_run : box27919_0_gram31_right.bind (run row27919Orientation.signs 28 0xa29592a4a574a274a754a793a593a573527397539253a352a791a5415341423132704250a394a19452739173217350739753537143717031) = box27919_0_gram33_run0 :=
  box27919_0_gram33_run0_eq

def box27919_0_gram33 : Tree 12 := .close 28 0xa29592a4a574a274a754a793a593a573527397539253a352a791a5415341423132704250a394a19452739173217350739753537143717031
private theorem box27919_0_gram33_checked : box27919_0_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram33_run (by decide +kernel)

def box27919_0_gram31 : Tree 12 := .split 11 0x32505273945090535341504140313270547143717031 3 7 (25519093134631) box27919_0_gram32 box27919_0_gram33
private theorem box27919_0_gram31_checked : box27919_0_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram29_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram31_run box27919_0_gram31_left_eq box27919_0_gram31_right_eq box27919_0_gram32_checked box27919_0_gram33_checked

def box27919_0_gram29 : Tree 12 := .split 0 0x0 1 7 (-96974383498957) box27919_0_gram30 box27919_0_gram31
private theorem box27919_0_gram29_checked : box27919_0_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram29_run box27919_0_gram29_left_eq box27919_0_gram29_right_eq box27919_0_gram30_checked box27919_0_gram31_checked

private theorem box27919_0_gram34_run : box27919_0_gram28_right.bind (run row27919Orientation.signs 0 0x0) = box27919_0_gram28_right :=
  run_from_zero row27919Orientation.signs 0 box27919_0_gram28_right

private def box27919_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram28_right 0 0 1 7 (-96974383498957) false).map Grid.toRows)
private def box27919_0_gram34_left : Option (Grid 12) := box27919_0_gram34_leftRows.map Grid.ofRows
private theorem box27919_0_gram34_left_eq : splitChild? row27919Orientation.signs box27919_0_gram28_right 0 0 1 7 (-96974383498957) false = box27919_0_gram34_left := by decide +kernel

private def box27919_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram28_right 0 0 1 7 (-96974383498957) true).map Grid.toRows)
private def box27919_0_gram34_right : Option (Grid 12) := box27919_0_gram34_rightRows.map Grid.ofRows
private theorem box27919_0_gram34_right_eq : splitChild? row27919Orientation.signs box27919_0_gram28_right 0 0 1 7 (-96974383498957) true = box27919_0_gram34_right := by decide +kernel

private def box27919_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram34_left.bind (run row27919Orientation.signs 26 0x732032a5a395a5745273a532a731a395a574a174a253a791a5419740a394a1949173975394539053534140313270547143717031))).map Grid.toRows)
private def box27919_0_gram35_run0 : Option (Grid 12) := box27919_0_gram35_run0Rows.map Grid.ofRows
private theorem box27919_0_gram35_run0_eq : (box27919_0_gram34_left.bind (run row27919Orientation.signs 26 0x732032a5a395a5745273a532a731a395a574a174a253a791a5419740a394a1949173975394539053534140313270547143717031)) = box27919_0_gram35_run0 := by decide +kernel

private theorem box27919_0_gram35_run : box27919_0_gram34_left.bind (run row27919Orientation.signs 26 0x732032a5a395a5745273a532a731a395a574a174a253a791a5419740a394a1949173975394539053534140313270547143717031) = box27919_0_gram35_run0 :=
  box27919_0_gram35_run0_eq

def box27919_0_gram35 : Tree 12 := .close 26 0x732032a5a395a5745273a532a731a395a574a174a253a791a5419740a394a1949173975394539053534140313270547143717031
private theorem box27919_0_gram35_checked : box27919_0_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram34_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram35_run (by decide +kernel)

private def box27919_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram34_right.bind (run row27919Orientation.signs 5 0x53414031547143717031))).map Grid.toRows)
private def box27919_0_gram36_run0 : Option (Grid 12) := box27919_0_gram36_run0Rows.map Grid.ofRows
private theorem box27919_0_gram36_run0_eq : (box27919_0_gram34_right.bind (run row27919Orientation.signs 5 0x53414031547143717031)) = box27919_0_gram36_run0 := by decide +kernel

private theorem box27919_0_gram36_run : box27919_0_gram34_right.bind (run row27919Orientation.signs 5 0x53414031547143717031) = box27919_0_gram36_run0 :=
  box27919_0_gram36_run0_eq

private def box27919_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram36_run0 0 0 3 7 (49337523256073) false).map Grid.toRows)
private def box27919_0_gram36_left : Option (Grid 12) := box27919_0_gram36_leftRows.map Grid.ofRows
private theorem box27919_0_gram36_left_eq : splitChild? row27919Orientation.signs box27919_0_gram36_run0 0 0 3 7 (49337523256073) false = box27919_0_gram36_left := by decide +kernel

private def box27919_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram36_run0 0 0 3 7 (49337523256073) true).map Grid.toRows)
private def box27919_0_gram36_right : Option (Grid 12) := box27919_0_gram36_rightRows.map Grid.ofRows
private theorem box27919_0_gram36_right_eq : splitChild? row27919Orientation.signs box27919_0_gram36_run0 0 0 3 7 (49337523256073) true = box27919_0_gram36_right := by decide +kernel

private def box27919_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram36_left.bind (run row27919Orientation.signs 27 0xa29592a4a574a274a754a593a5739253a543a352a791a5414231427032704250a394a194527391732173507397539453437170313270))).map Grid.toRows)
private def box27919_0_gram37_run0 : Option (Grid 12) := box27919_0_gram37_run0Rows.map Grid.ofRows
private theorem box27919_0_gram37_run0_eq : (box27919_0_gram36_left.bind (run row27919Orientation.signs 27 0xa29592a4a574a274a754a593a5739253a543a352a791a5414231427032704250a394a194527391732173507397539453437170313270)) = box27919_0_gram37_run0 := by decide +kernel

private theorem box27919_0_gram37_run : box27919_0_gram36_left.bind (run row27919Orientation.signs 27 0xa29592a4a574a274a754a593a5739253a543a352a791a5414231427032704250a394a194527391732173507397539453437170313270) = box27919_0_gram37_run0 :=
  box27919_0_gram37_run0_eq

def box27919_0_gram37 : Tree 12 := .close 27 0xa29592a4a574a274a754a593a5739253a543a352a791a5414231427032704250a394a194527391732173507397539453437170313270
private theorem box27919_0_gram37_checked : box27919_0_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram37_run (by decide +kernel)

private def box27919_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram36_right.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913270a194527391739753945370313270))).map Grid.toRows)
private def box27919_0_gram38_run0 : Option (Grid 12) := box27919_0_gram38_run0Rows.map Grid.ofRows
private theorem box27919_0_gram38_run0_eq : (box27919_0_gram36_right.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913270a194527391739753945370313270)) = box27919_0_gram38_run0 := by decide +kernel

private theorem box27919_0_gram38_run : box27919_0_gram36_right.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913270a194527391739753945370313270) = box27919_0_gram38_run0 :=
  box27919_0_gram38_run0_eq

def box27919_0_gram38 : Tree 12 := .close 12 0x32a5a395a574a7913270a194527391739753945370313270
private theorem box27919_0_gram38_checked : box27919_0_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram36_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram38_run (by decide +kernel)

def box27919_0_gram36 : Tree 12 := .split 5 0x53414031547143717031 3 7 (49337523256073) box27919_0_gram37 box27919_0_gram38
private theorem box27919_0_gram36_checked : box27919_0_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram34_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram36_run box27919_0_gram36_left_eq box27919_0_gram36_right_eq box27919_0_gram37_checked box27919_0_gram38_checked

def box27919_0_gram34 : Tree 12 := .split 0 0x0 1 7 (-96974383498957) box27919_0_gram35 box27919_0_gram36
private theorem box27919_0_gram34_checked : box27919_0_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram34_run box27919_0_gram34_left_eq box27919_0_gram34_right_eq box27919_0_gram35_checked box27919_0_gram36_checked

def box27919_0_gram28 : Tree 12 := .split 3 0x945043755471 3 7 (37428308195352) box27919_0_gram29 box27919_0_gram34
private theorem box27919_0_gram28_checked : box27919_0_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram27_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram28_run box27919_0_gram28_left_eq box27919_0_gram28_right_eq box27919_0_gram29_checked box27919_0_gram34_checked

private def box27919_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram27_right.bind (run row27919Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27919_0_gram39_run0 : Option (Grid 12) := box27919_0_gram39_run0Rows.map Grid.ofRows
private theorem box27919_0_gram39_run0_eq : (box27919_0_gram27_right.bind (run row27919Orientation.signs 2 0x43755471)) = box27919_0_gram39_run0 := by decide +kernel

private theorem box27919_0_gram39_run : box27919_0_gram27_right.bind (run row27919Orientation.signs 2 0x43755471) = box27919_0_gram39_run0 :=
  box27919_0_gram39_run0_eq

private def box27919_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram39_run0 0 0 3 7 (37428308195352) false).map Grid.toRows)
private def box27919_0_gram39_left : Option (Grid 12) := box27919_0_gram39_leftRows.map Grid.ofRows
private theorem box27919_0_gram39_left_eq : splitChild? row27919Orientation.signs box27919_0_gram39_run0 0 0 3 7 (37428308195352) false = box27919_0_gram39_left := by decide +kernel

private def box27919_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram39_run0 0 0 3 7 (37428308195352) true).map Grid.toRows)
private def box27919_0_gram39_right : Option (Grid 12) := box27919_0_gram39_rightRows.map Grid.ofRows
private theorem box27919_0_gram39_right_eq : splitChild? row27919Orientation.signs box27919_0_gram39_run0 0 0 3 7 (37428308195352) true = box27919_0_gram39_right := by decide +kernel

private theorem box27919_0_gram40_run : box27919_0_gram39_left.bind (run row27919Orientation.signs 0 0x0) = box27919_0_gram39_left :=
  run_from_zero row27919Orientation.signs 0 box27919_0_gram39_left

private def box27919_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram39_left 0 0 1 7 (-73155953377515) false).map Grid.toRows)
private def box27919_0_gram40_left : Option (Grid 12) := box27919_0_gram40_leftRows.map Grid.ofRows
private theorem box27919_0_gram40_left_eq : splitChild? row27919Orientation.signs box27919_0_gram39_left 0 0 1 7 (-73155953377515) false = box27919_0_gram40_left := by decide +kernel

private def box27919_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram39_left 0 0 1 7 (-73155953377515) true).map Grid.toRows)
private def box27919_0_gram40_right : Option (Grid 12) := box27919_0_gram40_rightRows.map Grid.ofRows
private theorem box27919_0_gram40_right_eq : splitChild? row27919Orientation.signs box27919_0_gram39_left 0 0 1 7 (-73155953377515) true = box27919_0_gram40_right := by decide +kernel

private def box27919_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram40_left.bind (run row27919Orientation.signs 5 0x94505041403154714371))).map Grid.toRows)
private def box27919_0_gram41_run0 : Option (Grid 12) := box27919_0_gram41_run0Rows.map Grid.ofRows
private theorem box27919_0_gram41_run0_eq : (box27919_0_gram40_left.bind (run row27919Orientation.signs 5 0x94505041403154714371)) = box27919_0_gram41_run0 := by decide +kernel

private theorem box27919_0_gram41_run : box27919_0_gram40_left.bind (run row27919Orientation.signs 5 0x94505041403154714371) = box27919_0_gram41_run0 :=
  box27919_0_gram41_run0_eq

private def box27919_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram41_run0 0 0 3 7 (25519093134631) false).map Grid.toRows)
private def box27919_0_gram41_left : Option (Grid 12) := box27919_0_gram41_leftRows.map Grid.ofRows
private theorem box27919_0_gram41_left_eq : splitChild? row27919Orientation.signs box27919_0_gram41_run0 0 0 3 7 (25519093134631) false = box27919_0_gram41_left := by decide +kernel

private def box27919_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram41_run0 0 0 3 7 (25519093134631) true).map Grid.toRows)
private def box27919_0_gram41_right : Option (Grid 12) := box27919_0_gram41_rightRows.map Grid.ofRows
private theorem box27919_0_gram41_right_eq : splitChild? row27919Orientation.signs box27919_0_gram41_run0 0 0 3 7 (25519093134631) true = box27919_0_gram41_right := by decide +kernel

private def box27919_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram41_left.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913250a194917397535371))).map Grid.toRows)
private def box27919_0_gram42_run0 : Option (Grid 12) := box27919_0_gram42_run0Rows.map Grid.ofRows
private theorem box27919_0_gram42_run0_eq : (box27919_0_gram41_left.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913250a194917397535371)) = box27919_0_gram42_run0 := by decide +kernel

private theorem box27919_0_gram42_run : box27919_0_gram41_left.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913250a194917397535371) = box27919_0_gram42_run0 :=
  box27919_0_gram42_run0_eq

def box27919_0_gram42 : Tree 12 := .close 10 0x32a5a395a5745273a7913250a194917397535371
private theorem box27919_0_gram42_checked : box27919_0_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram41_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram42_run (by decide +kernel)

private def box27919_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram41_right.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913250a194917397535371))).map Grid.toRows)
private def box27919_0_gram43_run0 : Option (Grid 12) := box27919_0_gram43_run0Rows.map Grid.ofRows
private theorem box27919_0_gram43_run0_eq : (box27919_0_gram41_right.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913250a194917397535371)) = box27919_0_gram43_run0 := by decide +kernel

private theorem box27919_0_gram43_run : box27919_0_gram41_right.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913250a194917397535371) = box27919_0_gram43_run0 :=
  box27919_0_gram43_run0_eq

def box27919_0_gram43 : Tree 12 := .close 10 0x32a5a395a5745273a7913250a194917397535371
private theorem box27919_0_gram43_checked : box27919_0_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram41_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram43_run (by decide +kernel)

def box27919_0_gram41 : Tree 12 := .split 5 0x94505041403154714371 3 7 (25519093134631) box27919_0_gram42 box27919_0_gram43
private theorem box27919_0_gram41_checked : box27919_0_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram40_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram41_run box27919_0_gram41_left_eq box27919_0_gram41_right_eq box27919_0_gram42_checked box27919_0_gram43_checked

private def box27919_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram40_right.bind (run row27919Orientation.signs 6 0x945032505041403154714371))).map Grid.toRows)
private def box27919_0_gram44_run0 : Option (Grid 12) := box27919_0_gram44_run0Rows.map Grid.ofRows
private theorem box27919_0_gram44_run0_eq : (box27919_0_gram40_right.bind (run row27919Orientation.signs 6 0x945032505041403154714371)) = box27919_0_gram44_run0 := by decide +kernel

private theorem box27919_0_gram44_run : box27919_0_gram40_right.bind (run row27919Orientation.signs 6 0x945032505041403154714371) = box27919_0_gram44_run0 :=
  box27919_0_gram44_run0_eq

private def box27919_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram44_run0 0 0 3 7 (25519093134631) false).map Grid.toRows)
private def box27919_0_gram44_left : Option (Grid 12) := box27919_0_gram44_leftRows.map Grid.ofRows
private theorem box27919_0_gram44_left_eq : splitChild? row27919Orientation.signs box27919_0_gram44_run0 0 0 3 7 (25519093134631) false = box27919_0_gram44_left := by decide +kernel

private def box27919_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram44_run0 0 0 3 7 (25519093134631) true).map Grid.toRows)
private def box27919_0_gram44_right : Option (Grid 12) := box27919_0_gram44_rightRows.map Grid.ofRows
private theorem box27919_0_gram44_right_eq : splitChild? row27919Orientation.signs box27919_0_gram44_run0 0 0 3 7 (25519093134631) true = box27919_0_gram44_right := by decide +kernel

private def box27919_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram44_left.bind (run row27919Orientation.signs 9 0x32a5a395a5745273a791a194917397535371))).map Grid.toRows)
private def box27919_0_gram45_run0 : Option (Grid 12) := box27919_0_gram45_run0Rows.map Grid.ofRows
private theorem box27919_0_gram45_run0_eq : (box27919_0_gram44_left.bind (run row27919Orientation.signs 9 0x32a5a395a5745273a791a194917397535371)) = box27919_0_gram45_run0 := by decide +kernel

private theorem box27919_0_gram45_run : box27919_0_gram44_left.bind (run row27919Orientation.signs 9 0x32a5a395a5745273a791a194917397535371) = box27919_0_gram45_run0 :=
  box27919_0_gram45_run0_eq

def box27919_0_gram45 : Tree 12 := .close 9 0x32a5a395a5745273a791a194917397535371
private theorem box27919_0_gram45_checked : box27919_0_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram44_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram45_run (by decide +kernel)

private def box27919_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram44_right.bind (run row27919Orientation.signs 9 0x32a5a395a574a791a1945273917397535371))).map Grid.toRows)
private def box27919_0_gram46_run0 : Option (Grid 12) := box27919_0_gram46_run0Rows.map Grid.ofRows
private theorem box27919_0_gram46_run0_eq : (box27919_0_gram44_right.bind (run row27919Orientation.signs 9 0x32a5a395a574a791a1945273917397535371)) = box27919_0_gram46_run0 := by decide +kernel

private theorem box27919_0_gram46_run : box27919_0_gram44_right.bind (run row27919Orientation.signs 9 0x32a5a395a574a791a1945273917397535371) = box27919_0_gram46_run0 :=
  box27919_0_gram46_run0_eq

def box27919_0_gram46 : Tree 12 := .close 9 0x32a5a395a574a791a1945273917397535371
private theorem box27919_0_gram46_checked : box27919_0_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram46_run (by decide +kernel)

def box27919_0_gram44 : Tree 12 := .split 6 0x945032505041403154714371 3 7 (25519093134631) box27919_0_gram45 box27919_0_gram46
private theorem box27919_0_gram44_checked : box27919_0_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram40_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram44_run box27919_0_gram44_left_eq box27919_0_gram44_right_eq box27919_0_gram45_checked box27919_0_gram46_checked

def box27919_0_gram40 : Tree 12 := .split 0 0x0 1 7 (-73155953377515) box27919_0_gram41 box27919_0_gram44
private theorem box27919_0_gram40_checked : box27919_0_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram40_run box27919_0_gram40_left_eq box27919_0_gram40_right_eq box27919_0_gram41_checked box27919_0_gram44_checked

private theorem box27919_0_gram47_run : box27919_0_gram39_right.bind (run row27919Orientation.signs 0 0x0) = box27919_0_gram39_right :=
  run_from_zero row27919Orientation.signs 0 box27919_0_gram39_right

private def box27919_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram39_right 0 0 1 7 (-73155953377515) false).map Grid.toRows)
private def box27919_0_gram47_left : Option (Grid 12) := box27919_0_gram47_leftRows.map Grid.ofRows
private theorem box27919_0_gram47_left_eq : splitChild? row27919Orientation.signs box27919_0_gram39_right 0 0 1 7 (-73155953377515) false = box27919_0_gram47_left := by decide +kernel

private def box27919_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram39_right 0 0 1 7 (-73155953377515) true).map Grid.toRows)
private def box27919_0_gram47_right : Option (Grid 12) := box27919_0_gram47_rightRows.map Grid.ofRows
private theorem box27919_0_gram47_right_eq : splitChild? row27919Orientation.signs box27919_0_gram39_right 0 0 1 7 (-73155953377515) true = box27919_0_gram47_right := by decide +kernel

private def box27919_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram47_left.bind (run row27919Orientation.signs 4 0x9450534154714371))).map Grid.toRows)
private def box27919_0_gram48_run0 : Option (Grid 12) := box27919_0_gram48_run0Rows.map Grid.ofRows
private theorem box27919_0_gram48_run0_eq : (box27919_0_gram47_left.bind (run row27919Orientation.signs 4 0x9450534154714371)) = box27919_0_gram48_run0 := by decide +kernel

private theorem box27919_0_gram48_run : box27919_0_gram47_left.bind (run row27919Orientation.signs 4 0x9450534154714371) = box27919_0_gram48_run0 :=
  box27919_0_gram48_run0_eq

private def box27919_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram48_run0 0 0 3 7 (49337523256073) false).map Grid.toRows)
private def box27919_0_gram48_left : Option (Grid 12) := box27919_0_gram48_leftRows.map Grid.ofRows
private theorem box27919_0_gram48_left_eq : splitChild? row27919Orientation.signs box27919_0_gram48_run0 0 0 3 7 (49337523256073) false = box27919_0_gram48_left := by decide +kernel

private def box27919_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram48_run0 0 0 3 7 (49337523256073) true).map Grid.toRows)
private def box27919_0_gram48_right : Option (Grid 12) := box27919_0_gram48_rightRows.map Grid.ofRows
private theorem box27919_0_gram48_right_eq : splitChild? row27919Orientation.signs box27919_0_gram48_run0 0 0 3 7 (49337523256073) true = box27919_0_gram48_right := by decide +kernel

private def box27919_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram48_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_0_gram49_run0 : Option (Grid 12) := box27919_0_gram49_run0Rows.map Grid.ofRows
private theorem box27919_0_gram49_run0_eq : (box27919_0_gram48_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913270a19491739753945343717031)) = box27919_0_gram49_run0 := by decide +kernel

private theorem box27919_0_gram49_run : box27919_0_gram48_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913270a19491739753945343717031) = box27919_0_gram49_run0 :=
  box27919_0_gram49_run0_eq

def box27919_0_gram49 : Tree 12 := .close 11 0x32a5a395a574a7913270a19491739753945343717031
private theorem box27919_0_gram49_checked : box27919_0_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram48_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram49_run (by decide +kernel)

private def box27919_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram48_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_0_gram50_run0 : Option (Grid 12) := box27919_0_gram50_run0Rows.map Grid.ofRows
private theorem box27919_0_gram50_run0_eq : (box27919_0_gram48_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739753945343717031)) = box27919_0_gram50_run0 := by decide +kernel

private theorem box27919_0_gram50_run : box27919_0_gram48_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739753945343717031) = box27919_0_gram50_run0 :=
  box27919_0_gram50_run0_eq

def box27919_0_gram50 : Tree 12 := .close 13 0x32a5a395a5745273a79153413270a19491739753945343717031
private theorem box27919_0_gram50_checked : box27919_0_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram48_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram50_run (by decide +kernel)

def box27919_0_gram48 : Tree 12 := .split 4 0x9450534154714371 3 7 (49337523256073) box27919_0_gram49 box27919_0_gram50
private theorem box27919_0_gram48_checked : box27919_0_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram47_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram48_run box27919_0_gram48_left_eq box27919_0_gram48_right_eq box27919_0_gram49_checked box27919_0_gram50_checked

private def box27919_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram47_right.bind (run row27919Orientation.signs 9 0x945090535341504140315471437150717031))).map Grid.toRows)
private def box27919_0_gram51_run0 : Option (Grid 12) := box27919_0_gram51_run0Rows.map Grid.ofRows
private theorem box27919_0_gram51_run0_eq : (box27919_0_gram47_right.bind (run row27919Orientation.signs 9 0x945090535341504140315471437150717031)) = box27919_0_gram51_run0 := by decide +kernel

private theorem box27919_0_gram51_run : box27919_0_gram47_right.bind (run row27919Orientation.signs 9 0x945090535341504140315471437150717031) = box27919_0_gram51_run0 :=
  box27919_0_gram51_run0_eq

private def box27919_0_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram51_run0 0 0 3 7 (49337523256073) false).map Grid.toRows)
private def box27919_0_gram51_left : Option (Grid 12) := box27919_0_gram51_leftRows.map Grid.ofRows
private theorem box27919_0_gram51_left_eq : splitChild? row27919Orientation.signs box27919_0_gram51_run0 0 0 3 7 (49337523256073) false = box27919_0_gram51_left := by decide +kernel

private def box27919_0_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram51_run0 0 0 3 7 (49337523256073) true).map Grid.toRows)
private def box27919_0_gram51_right : Option (Grid 12) := box27919_0_gram51_rightRows.map Grid.ofRows
private theorem box27919_0_gram51_right_eq : splitChild? row27919Orientation.signs box27919_0_gram51_run0 0 0 3 7 (49337523256073) true = box27919_0_gram51_right := by decide +kernel

private def box27919_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram51_left.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913250a194527391735073975370313270))).map Grid.toRows)
private def box27919_0_gram52_run0 : Option (Grid 12) := box27919_0_gram52_run0Rows.map Grid.ofRows
private theorem box27919_0_gram52_run0_eq : (box27919_0_gram51_left.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913250a194527391735073975370313270)) = box27919_0_gram52_run0 := by decide +kernel

private theorem box27919_0_gram52_run : box27919_0_gram51_left.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913250a194527391735073975370313270) = box27919_0_gram52_run0 :=
  box27919_0_gram52_run0_eq

def box27919_0_gram52 : Tree 12 := .close 12 0x32a5a395a574a7913250a194527391735073975370313270
private theorem box27919_0_gram52_checked : box27919_0_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram51_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram52_run (by decide +kernel)

private def box27919_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram51_right.bind (run row27919Orientation.signs 11 0x732032a5a395a5745273a7913270a194917397535371))).map Grid.toRows)
private def box27919_0_gram53_run0 : Option (Grid 12) := box27919_0_gram53_run0Rows.map Grid.ofRows
private theorem box27919_0_gram53_run0_eq : (box27919_0_gram51_right.bind (run row27919Orientation.signs 11 0x732032a5a395a5745273a7913270a194917397535371)) = box27919_0_gram53_run0 := by decide +kernel

private theorem box27919_0_gram53_run : box27919_0_gram51_right.bind (run row27919Orientation.signs 11 0x732032a5a395a5745273a7913270a194917397535371) = box27919_0_gram53_run0 :=
  box27919_0_gram53_run0_eq

def box27919_0_gram53 : Tree 12 := .close 11 0x732032a5a395a5745273a7913270a194917397535371
private theorem box27919_0_gram53_checked : box27919_0_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram51_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram53_run (by decide +kernel)

def box27919_0_gram51 : Tree 12 := .split 9 0x945090535341504140315471437150717031 3 7 (49337523256073) box27919_0_gram52 box27919_0_gram53
private theorem box27919_0_gram51_checked : box27919_0_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram47_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram51_run box27919_0_gram51_left_eq box27919_0_gram51_right_eq box27919_0_gram52_checked box27919_0_gram53_checked

def box27919_0_gram47 : Tree 12 := .split 0 0x0 1 7 (-73155953377515) box27919_0_gram48 box27919_0_gram51
private theorem box27919_0_gram47_checked : box27919_0_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram39_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram47_run box27919_0_gram47_left_eq box27919_0_gram47_right_eq box27919_0_gram48_checked box27919_0_gram51_checked

def box27919_0_gram39 : Tree 12 := .split 2 0x43755471 3 7 (37428308195352) box27919_0_gram40 box27919_0_gram47
private theorem box27919_0_gram39_checked : box27919_0_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram27_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram39_run box27919_0_gram39_left_eq box27919_0_gram39_right_eq box27919_0_gram40_checked box27919_0_gram47_checked

def box27919_0_gram27 : Tree 12 := .split 1 0x9783 1 7 (-85065168438236) box27919_0_gram28 box27919_0_gram39
private theorem box27919_0_gram27_checked : box27919_0_gram27.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram27_run box27919_0_gram27_left_eq box27919_0_gram27_right_eq box27919_0_gram28_checked box27919_0_gram39_checked

private theorem box27919_0_gram54_run : box27919_0_gram26_right.bind (run row27919Orientation.signs 0 0x0) = box27919_0_gram26_right :=
  run_from_zero row27919Orientation.signs 0 box27919_0_gram26_right

private def box27919_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram26_right 0 0 1 7 (-85065168438236) false).map Grid.toRows)
private def box27919_0_gram54_left : Option (Grid 12) := box27919_0_gram54_leftRows.map Grid.ofRows
private theorem box27919_0_gram54_left_eq : splitChild? row27919Orientation.signs box27919_0_gram26_right 0 0 1 7 (-85065168438236) false = box27919_0_gram54_left := by decide +kernel

private def box27919_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram26_right 0 0 1 7 (-85065168438236) true).map Grid.toRows)
private def box27919_0_gram54_right : Option (Grid 12) := box27919_0_gram54_rightRows.map Grid.ofRows
private theorem box27919_0_gram54_right_eq : splitChild? row27919Orientation.signs box27919_0_gram26_right 0 0 1 7 (-85065168438236) true = box27919_0_gram54_right := by decide +kernel

private def box27919_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram54_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27919_0_gram55_run0 : Option (Grid 12) := box27919_0_gram55_run0Rows.map Grid.ofRows
private theorem box27919_0_gram55_run0_eq : (box27919_0_gram54_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_0_gram55_run0 := by decide +kernel

private theorem box27919_0_gram55_run : box27919_0_gram54_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_0_gram55_run0 :=
  box27919_0_gram55_run0_eq

private def box27919_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram55_run0 0 0 3 7 (85065168438236) false).map Grid.toRows)
private def box27919_0_gram55_left : Option (Grid 12) := box27919_0_gram55_leftRows.map Grid.ofRows
private theorem box27919_0_gram55_left_eq : splitChild? row27919Orientation.signs box27919_0_gram55_run0 0 0 3 7 (85065168438236) false = box27919_0_gram55_left := by decide +kernel

private def box27919_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram55_run0 0 0 3 7 (85065168438236) true).map Grid.toRows)
private def box27919_0_gram55_right : Option (Grid 12) := box27919_0_gram55_rightRows.map Grid.ofRows
private theorem box27919_0_gram55_right_eq : splitChild? row27919Orientation.signs box27919_0_gram55_run0 0 0 3 7 (85065168438236) true = box27919_0_gram55_right := by decide +kernel

private def box27919_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram55_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_0_gram56_run0 : Option (Grid 12) := box27919_0_gram56_run0Rows.map Grid.ofRows
private theorem box27919_0_gram56_run0_eq : (box27919_0_gram55_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_0_gram56_run0 := by decide +kernel

private theorem box27919_0_gram56_run : box27919_0_gram55_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_0_gram56_run0 :=
  box27919_0_gram56_run0_eq

private def box27919_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram56_run0 0 0 1 7 (-96974383498957) false).map Grid.toRows)
private def box27919_0_gram56_left : Option (Grid 12) := box27919_0_gram56_leftRows.map Grid.ofRows
private theorem box27919_0_gram56_left_eq : splitChild? row27919Orientation.signs box27919_0_gram56_run0 0 0 1 7 (-96974383498957) false = box27919_0_gram56_left := by decide +kernel

private def box27919_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram56_run0 0 0 1 7 (-96974383498957) true).map Grid.toRows)
private def box27919_0_gram56_right : Option (Grid 12) := box27919_0_gram56_rightRows.map Grid.ofRows
private theorem box27919_0_gram56_right_eq : splitChild? row27919Orientation.signs box27919_0_gram56_run0 0 0 1 7 (-96974383498957) true = box27919_0_gram56_right := by decide +kernel

private def box27919_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram56_left.bind (run row27919Orientation.signs 13 0x3210854153412130321043712130321043755471537182713271))).map Grid.toRows)
private def box27919_0_gram57_run0 : Option (Grid 12) := box27919_0_gram57_run0Rows.map Grid.ofRows
private theorem box27919_0_gram57_run0_eq : (box27919_0_gram56_left.bind (run row27919Orientation.signs 13 0x3210854153412130321043712130321043755471537182713271)) = box27919_0_gram57_run0 := by decide +kernel

private theorem box27919_0_gram57_run : box27919_0_gram56_left.bind (run row27919Orientation.signs 13 0x3210854153412130321043712130321043755471537182713271) = box27919_0_gram57_run0 :=
  box27919_0_gram57_run0_eq

private def box27919_0_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram57_run0 0 0 3 7 (73155953377515) false).map Grid.toRows)
private def box27919_0_gram57_left : Option (Grid 12) := box27919_0_gram57_leftRows.map Grid.ofRows
private theorem box27919_0_gram57_left_eq : splitChild? row27919Orientation.signs box27919_0_gram57_run0 0 0 3 7 (73155953377515) false = box27919_0_gram57_left := by decide +kernel

private def box27919_0_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram57_run0 0 0 3 7 (73155953377515) true).map Grid.toRows)
private def box27919_0_gram57_right : Option (Grid 12) := box27919_0_gram57_rightRows.map Grid.ofRows
private theorem box27919_0_gram57_right_eq : splitChild? row27919Orientation.signs box27919_0_gram57_run0 0 0 3 7 (73155953377515) true = box27919_0_gram57_right := by decide +kernel

private def box27919_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram57_left.bind (run row27919Orientation.signs 24 0x90a4a062a2956084a2539253a5438471a541534140315287a394a1948573827391738173907380739753945343717031))).map Grid.toRows)
private def box27919_0_gram58_run0 : Option (Grid 12) := box27919_0_gram58_run0Rows.map Grid.ofRows
private theorem box27919_0_gram58_run0_eq : (box27919_0_gram57_left.bind (run row27919Orientation.signs 24 0x90a4a062a2956084a2539253a5438471a541534140315287a394a1948573827391738173907380739753945343717031)) = box27919_0_gram58_run0 := by decide +kernel

private theorem box27919_0_gram58_run : box27919_0_gram57_left.bind (run row27919Orientation.signs 24 0x90a4a062a2956084a2539253a5438471a541534140315287a394a1948573827391738173907380739753945343717031) = box27919_0_gram58_run0 :=
  box27919_0_gram58_run0_eq

def box27919_0_gram58 : Tree 12 := .close 24 0x90a4a062a2956084a2539253a5438471a541534140315287a394a1948573827391738173907380739753945343717031
private theorem box27919_0_gram58_checked : box27919_0_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram57_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram58_run (by decide +kernel)

private def box27919_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram57_right.bind (run row27919Orientation.signs 32 0x90a440a3a0539053a062a031a395a295a19460849253a54391528471a5414031502121305287a394a194857382739173817380735073975394539253437132717031))).map Grid.toRows)
private def box27919_0_gram59_run0 : Option (Grid 12) := box27919_0_gram59_run0Rows.map Grid.ofRows
private theorem box27919_0_gram59_run0_eq : (box27919_0_gram57_right.bind (run row27919Orientation.signs 32 0x90a440a3a0539053a062a031a395a295a19460849253a54391528471a5414031502121305287a394a194857382739173817380735073975394539253437132717031)) = box27919_0_gram59_run0 := by decide +kernel

private def box27919_0_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram59_run0.bind (run row27919Orientation.signs 1 0x90a4))).map Grid.toRows)
private def box27919_0_gram59_run32 : Option (Grid 12) := box27919_0_gram59_run32Rows.map Grid.ofRows
private theorem box27919_0_gram59_run32_eq : (box27919_0_gram59_run0.bind (run row27919Orientation.signs 1 0x90a4)) = box27919_0_gram59_run32 := by decide +kernel

private theorem box27919_0_gram59_run : box27919_0_gram57_right.bind (run row27919Orientation.signs 33 0x90a440a3a0539053a062a031a395a295a19460849253a54391528471a5414031502121305287a394a194857382739173817380735073975394539253437132717031) = box27919_0_gram59_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x90a440a3a0539053a062a031a395a295a19460849253a54391528471a5414031502121305287a394a194857382739173817380735073975394539253437132717031 box27919_0_gram59_run0_eq (box27919_0_gram59_run32_eq)

def box27919_0_gram59 : Tree 12 := .close 33 0x90a440a3a0539053a062a031a395a295a19460849253a54391528471a5414031502121305287a394a194857382739173817380735073975394539253437132717031
private theorem box27919_0_gram59_checked : box27919_0_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram57_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram59_run (by decide +kernel)

def box27919_0_gram57 : Tree 12 := .split 13 0x3210854153412130321043712130321043755471537182713271 3 7 (73155953377515) box27919_0_gram58 box27919_0_gram59
private theorem box27919_0_gram57_checked : box27919_0_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram56_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram57_run box27919_0_gram57_left_eq box27919_0_gram57_right_eq box27919_0_gram58_checked box27919_0_gram59_checked

private def box27919_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram56_right.bind (run row27919Orientation.signs 6 0x534143713270437554717031))).map Grid.toRows)
private def box27919_0_gram60_run0 : Option (Grid 12) := box27919_0_gram60_run0Rows.map Grid.ofRows
private theorem box27919_0_gram60_run0_eq : (box27919_0_gram56_right.bind (run row27919Orientation.signs 6 0x534143713270437554717031)) = box27919_0_gram60_run0 := by decide +kernel

private theorem box27919_0_gram60_run : box27919_0_gram56_right.bind (run row27919Orientation.signs 6 0x534143713270437554717031) = box27919_0_gram60_run0 :=
  box27919_0_gram60_run0_eq

private def box27919_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram60_run0 0 0 3 7 (73155953377515) false).map Grid.toRows)
private def box27919_0_gram60_left : Option (Grid 12) := box27919_0_gram60_leftRows.map Grid.ofRows
private theorem box27919_0_gram60_left_eq : splitChild? row27919Orientation.signs box27919_0_gram60_run0 0 0 3 7 (73155953377515) false = box27919_0_gram60_left := by decide +kernel

private def box27919_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram60_run0 0 0 3 7 (73155953377515) true).map Grid.toRows)
private def box27919_0_gram60_right : Option (Grid 12) := box27919_0_gram60_rightRows.map Grid.ofRows
private theorem box27919_0_gram60_right_eq : splitChild? row27919Orientation.signs box27919_0_gram60_run0 0 0 3 7 (73155953377515) true = box27919_0_gram60_right := by decide +kernel

private def box27919_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram60_left.bind (run row27919Orientation.signs 18 0xa1323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_0_gram61_run0 : Option (Grid 12) := box27919_0_gram61_run0Rows.map Grid.ofRows
private theorem box27919_0_gram61_run0_eq : (box27919_0_gram60_left.bind (run row27919Orientation.signs 18 0xa1323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031)) = box27919_0_gram61_run0 := by decide +kernel

private theorem box27919_0_gram61_run : box27919_0_gram60_left.bind (run row27919Orientation.signs 18 0xa1323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031) = box27919_0_gram61_run0 :=
  box27919_0_gram61_run0_eq

def box27919_0_gram61 : Tree 12 := .close 18 0xa1323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031
private theorem box27919_0_gram61_checked : box27919_0_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram60_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram61_run (by decide +kernel)

private def box27919_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram60_right.bind (run row27919Orientation.signs 32 0x90a440a3a043a062a031a395a2956084a574527390739453a2539253a543a7918471a541534140313270a394a194527391738173807397539453437132717031))).map Grid.toRows)
private def box27919_0_gram62_run0 : Option (Grid 12) := box27919_0_gram62_run0Rows.map Grid.ofRows
private theorem box27919_0_gram62_run0_eq : (box27919_0_gram60_right.bind (run row27919Orientation.signs 32 0x90a440a3a043a062a031a395a2956084a574527390739453a2539253a543a7918471a541534140313270a394a194527391738173807397539453437132717031)) = box27919_0_gram62_run0 := by decide +kernel

private theorem box27919_0_gram62_run : box27919_0_gram60_right.bind (run row27919Orientation.signs 32 0x90a440a3a043a062a031a395a2956084a574527390739453a2539253a543a7918471a541534140313270a394a194527391738173807397539453437132717031) = box27919_0_gram62_run0 :=
  box27919_0_gram62_run0_eq

def box27919_0_gram62 : Tree 12 := .close 32 0x90a440a3a043a062a031a395a2956084a574527390739453a2539253a543a7918471a541534140313270a394a194527391738173807397539453437132717031
private theorem box27919_0_gram62_checked : box27919_0_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram60_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram62_run (by decide +kernel)

def box27919_0_gram60 : Tree 12 := .split 6 0x534143713270437554717031 3 7 (73155953377515) box27919_0_gram61 box27919_0_gram62
private theorem box27919_0_gram60_checked : box27919_0_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram56_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram60_run box27919_0_gram60_left_eq box27919_0_gram60_right_eq box27919_0_gram61_checked box27919_0_gram62_checked

def box27919_0_gram56 : Tree 12 := .split 1 0x9783 1 7 (-96974383498957) box27919_0_gram57 box27919_0_gram60
private theorem box27919_0_gram56_checked : box27919_0_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram55_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram56_run box27919_0_gram56_left_eq box27919_0_gram56_right_eq box27919_0_gram57_checked box27919_0_gram60_checked

private def box27919_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram55_right.bind (run row27919Orientation.signs 13 0x4350213032105021213032108273213032102130321021733271))).map Grid.toRows)
private def box27919_0_gram63_run0 : Option (Grid 12) := box27919_0_gram63_run0Rows.map Grid.ofRows
private theorem box27919_0_gram63_run0_eq : (box27919_0_gram55_right.bind (run row27919Orientation.signs 13 0x4350213032105021213032108273213032102130321021733271)) = box27919_0_gram63_run0 := by decide +kernel

private theorem box27919_0_gram63_run : box27919_0_gram55_right.bind (run row27919Orientation.signs 13 0x4350213032105021213032108273213032102130321021733271) = box27919_0_gram63_run0 :=
  box27919_0_gram63_run0_eq

private def box27919_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram63_run0 0 0 1 7 (-96974383498957) false).map Grid.toRows)
private def box27919_0_gram63_left : Option (Grid 12) := box27919_0_gram63_leftRows.map Grid.ofRows
private theorem box27919_0_gram63_left_eq : splitChild? row27919Orientation.signs box27919_0_gram63_run0 0 0 1 7 (-96974383498957) false = box27919_0_gram63_left := by decide +kernel

private def box27919_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram63_run0 0 0 1 7 (-96974383498957) true).map Grid.toRows)
private def box27919_0_gram63_right : Option (Grid 12) := box27919_0_gram63_rightRows.map Grid.ofRows
private theorem box27919_0_gram63_right_eq : splitChild? row27919Orientation.signs box27919_0_gram63_run0 0 0 1 7 (-96974383498957) true = box27919_0_gram63_right := by decide +kernel

private def box27919_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram63_left.bind (run row27919Orientation.signs 24 0x216363826182213063203210618460848273847140516480213032102173807350438132703254714371827132717031))).map Grid.toRows)
private def box27919_0_gram64_run0 : Option (Grid 12) := box27919_0_gram64_run0Rows.map Grid.ofRows
private theorem box27919_0_gram64_run0_eq : (box27919_0_gram63_left.bind (run row27919Orientation.signs 24 0x216363826182213063203210618460848273847140516480213032102173807350438132703254714371827132717031)) = box27919_0_gram64_run0 := by decide +kernel

private theorem box27919_0_gram64_run : box27919_0_gram63_left.bind (run row27919Orientation.signs 24 0x216363826182213063203210618460848273847140516480213032102173807350438132703254714371827132717031) = box27919_0_gram64_run0 :=
  box27919_0_gram64_run0_eq

def box27919_0_gram64 : Tree 12 := .close 24 0x216363826182213063203210618460848273847140516480213032102173807350438132703254714371827132717031
private theorem box27919_0_gram64_checked : box27919_0_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram63_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram64_run (by decide +kernel)

private def box27919_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram63_right.bind (run row27919Orientation.signs 6 0x405150434350504354714371))).map Grid.toRows)
private def box27919_0_gram65_run0 : Option (Grid 12) := box27919_0_gram65_run0Rows.map Grid.ofRows
private theorem box27919_0_gram65_run0_eq : (box27919_0_gram63_right.bind (run row27919Orientation.signs 6 0x405150434350504354714371)) = box27919_0_gram65_run0 := by decide +kernel

private theorem box27919_0_gram65_run : box27919_0_gram63_right.bind (run row27919Orientation.signs 6 0x405150434350504354714371) = box27919_0_gram65_run0 :=
  box27919_0_gram65_run0_eq

private def box27919_0_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram65_run0 0 0 3 7 (96974383498957) false).map Grid.toRows)
private def box27919_0_gram65_left : Option (Grid 12) := box27919_0_gram65_leftRows.map Grid.ofRows
private theorem box27919_0_gram65_left_eq : splitChild? row27919Orientation.signs box27919_0_gram65_run0 0 0 3 7 (96974383498957) false = box27919_0_gram65_left := by decide +kernel

private def box27919_0_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram65_run0 0 0 3 7 (96974383498957) true).map Grid.toRows)
private def box27919_0_gram65_right : Option (Grid 12) := box27919_0_gram65_rightRows.map Grid.ofRows
private theorem box27919_0_gram65_right_eq : splitChild? row27919Orientation.signs box27919_0_gram65_run0 0 0 3 7 (96974383498957) true = box27919_0_gram65_right := by decide +kernel

private def box27919_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram65_left.bind (run row27919Orientation.signs 11 0x20866082806260848471403182738173807343717031))).map Grid.toRows)
private def box27919_0_gram66_run0 : Option (Grid 12) := box27919_0_gram66_run0Rows.map Grid.ofRows
private theorem box27919_0_gram66_run0_eq : (box27919_0_gram65_left.bind (run row27919Orientation.signs 11 0x20866082806260848471403182738173807343717031)) = box27919_0_gram66_run0 := by decide +kernel

private theorem box27919_0_gram66_run : box27919_0_gram65_left.bind (run row27919Orientation.signs 11 0x20866082806260848471403182738173807343717031) = box27919_0_gram66_run0 :=
  box27919_0_gram66_run0_eq

def box27919_0_gram66 : Tree 12 := .close 11 0x20866082806260848471403182738173807343717031
private theorem box27919_0_gram66_checked : box27919_0_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram65_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram66_run (by decide +kernel)

private def box27919_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram65_right.bind (run row27919Orientation.signs 7 0x8062608482738073703232717031))).map Grid.toRows)
private def box27919_0_gram67_run0 : Option (Grid 12) := box27919_0_gram67_run0Rows.map Grid.ofRows
private theorem box27919_0_gram67_run0_eq : (box27919_0_gram65_right.bind (run row27919Orientation.signs 7 0x8062608482738073703232717031)) = box27919_0_gram67_run0 := by decide +kernel

private theorem box27919_0_gram67_run : box27919_0_gram65_right.bind (run row27919Orientation.signs 7 0x8062608482738073703232717031) = box27919_0_gram67_run0 :=
  box27919_0_gram67_run0_eq

def box27919_0_gram67 : Tree 12 := .close 7 0x8062608482738073703232717031
private theorem box27919_0_gram67_checked : box27919_0_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram65_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram67_run (by decide +kernel)

def box27919_0_gram65 : Tree 12 := .split 6 0x405150434350504354714371 3 7 (96974383498957) box27919_0_gram66 box27919_0_gram67
private theorem box27919_0_gram65_checked : box27919_0_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram63_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram65_run box27919_0_gram65_left_eq box27919_0_gram65_right_eq box27919_0_gram66_checked box27919_0_gram67_checked

def box27919_0_gram63 : Tree 12 := .split 13 0x4350213032105021213032108273213032102130321021733271 1 7 (-96974383498957) box27919_0_gram64 box27919_0_gram65
private theorem box27919_0_gram63_checked : box27919_0_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram55_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram63_run box27919_0_gram63_left_eq box27919_0_gram63_right_eq box27919_0_gram64_checked box27919_0_gram65_checked

def box27919_0_gram55 : Tree 12 := .split 1 0x8271 3 7 (85065168438236) box27919_0_gram56 box27919_0_gram63
private theorem box27919_0_gram55_checked : box27919_0_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram54_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram55_run box27919_0_gram55_left_eq box27919_0_gram55_right_eq box27919_0_gram56_checked box27919_0_gram63_checked

private def box27919_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram54_right.bind (run row27919Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27919_0_gram68_run0 : Option (Grid 12) := box27919_0_gram68_run0Rows.map Grid.ofRows
private theorem box27919_0_gram68_run0_eq : (box27919_0_gram54_right.bind (run row27919Orientation.signs 2 0x85415471)) = box27919_0_gram68_run0 := by decide +kernel

private theorem box27919_0_gram68_run : box27919_0_gram54_right.bind (run row27919Orientation.signs 2 0x85415471) = box27919_0_gram68_run0 :=
  box27919_0_gram68_run0_eq

private def box27919_0_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram68_run0 0 0 3 7 (85065168438236) false).map Grid.toRows)
private def box27919_0_gram68_left : Option (Grid 12) := box27919_0_gram68_leftRows.map Grid.ofRows
private theorem box27919_0_gram68_left_eq : splitChild? row27919Orientation.signs box27919_0_gram68_run0 0 0 3 7 (85065168438236) false = box27919_0_gram68_left := by decide +kernel

private def box27919_0_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram68_run0 0 0 3 7 (85065168438236) true).map Grid.toRows)
private def box27919_0_gram68_right : Option (Grid 12) := box27919_0_gram68_rightRows.map Grid.ofRows
private theorem box27919_0_gram68_right_eq : splitChild? row27919Orientation.signs box27919_0_gram68_run0 0 0 3 7 (85065168438236) true = box27919_0_gram68_right := by decide +kernel

private def box27919_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram68_left.bind (run row27919Orientation.signs 4 0x9475975397834375))).map Grid.toRows)
private def box27919_0_gram69_run0 : Option (Grid 12) := box27919_0_gram69_run0Rows.map Grid.ofRows
private theorem box27919_0_gram69_run0_eq : (box27919_0_gram68_left.bind (run row27919Orientation.signs 4 0x9475975397834375)) = box27919_0_gram69_run0 := by decide +kernel

private theorem box27919_0_gram69_run : box27919_0_gram68_left.bind (run row27919Orientation.signs 4 0x9475975397834375) = box27919_0_gram69_run0 :=
  box27919_0_gram69_run0_eq

private def box27919_0_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram69_run0 0 0 1 7 (-73155953377515) false).map Grid.toRows)
private def box27919_0_gram69_left : Option (Grid 12) := box27919_0_gram69_leftRows.map Grid.ofRows
private theorem box27919_0_gram69_left_eq : splitChild? row27919Orientation.signs box27919_0_gram69_run0 0 0 1 7 (-73155953377515) false = box27919_0_gram69_left := by decide +kernel

private def box27919_0_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram69_run0 0 0 1 7 (-73155953377515) true).map Grid.toRows)
private def box27919_0_gram69_right : Option (Grid 12) := box27919_0_gram69_rightRows.map Grid.ofRows
private theorem box27919_0_gram69_right_eq : splitChild? row27919Orientation.signs box27919_0_gram69_run0 0 0 1 7 (-73155953377515) true = box27919_0_gram69_right := by decide +kernel

private def box27919_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram69_left.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_0_gram70_run0 : Option (Grid 12) := box27919_0_gram70_run0Rows.map Grid.ofRows
private theorem box27919_0_gram70_run0_eq : (box27919_0_gram69_left.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_0_gram70_run0 := by decide +kernel

private theorem box27919_0_gram70_run : box27919_0_gram69_left.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_0_gram70_run0 :=
  box27919_0_gram70_run0_eq

private def box27919_0_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram70_run0 0 0 3 7 (73155953377515) false).map Grid.toRows)
private def box27919_0_gram70_left : Option (Grid 12) := box27919_0_gram70_leftRows.map Grid.ofRows
private theorem box27919_0_gram70_left_eq : splitChild? row27919Orientation.signs box27919_0_gram70_run0 0 0 3 7 (73155953377515) false = box27919_0_gram70_left := by decide +kernel

private def box27919_0_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram70_run0 0 0 3 7 (73155953377515) true).map Grid.toRows)
private def box27919_0_gram70_right : Option (Grid 12) := box27919_0_gram70_rightRows.map Grid.ofRows
private theorem box27919_0_gram70_right_eq : splitChild? row27919Orientation.signs box27919_0_gram70_run0 0 0 3 7 (73155953377515) true = box27919_0_gram70_right := by decide +kernel

private def box27919_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram70_left.bind (run row27919Orientation.signs 13 0x732032a5a395a5745273a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_0_gram71_run0 : Option (Grid 12) := box27919_0_gram71_run0Rows.map Grid.ofRows
private theorem box27919_0_gram71_run0_eq : (box27919_0_gram70_left.bind (run row27919Orientation.signs 13 0x732032a5a395a5745273a7913270a19491739753945343717031)) = box27919_0_gram71_run0 := by decide +kernel

private theorem box27919_0_gram71_run : box27919_0_gram70_left.bind (run row27919Orientation.signs 13 0x732032a5a395a5745273a7913270a19491739753945343717031) = box27919_0_gram71_run0 :=
  box27919_0_gram71_run0_eq

def box27919_0_gram71 : Tree 12 := .close 13 0x732032a5a395a5745273a7913270a19491739753945343717031
private theorem box27919_0_gram71_checked : box27919_0_gram71.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram70_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram71_run (by decide +kernel)

private def box27919_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram70_right.bind (run row27919Orientation.signs 20 0x732032a5a395a574a593a352a791a574a17452739753a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_0_gram72_run0 : Option (Grid 12) := box27919_0_gram72_run0Rows.map Grid.ofRows
private theorem box27919_0_gram72_run0_eq : (box27919_0_gram70_right.bind (run row27919Orientation.signs 20 0x732032a5a395a574a593a352a791a574a17452739753a79153413270a19491739753945343717031)) = box27919_0_gram72_run0 := by decide +kernel

private theorem box27919_0_gram72_run : box27919_0_gram70_right.bind (run row27919Orientation.signs 20 0x732032a5a395a574a593a352a791a574a17452739753a79153413270a19491739753945343717031) = box27919_0_gram72_run0 :=
  box27919_0_gram72_run0_eq

def box27919_0_gram72 : Tree 12 := .close 20 0x732032a5a395a574a593a352a791a574a17452739753a79153413270a19491739753945343717031
private theorem box27919_0_gram72_checked : box27919_0_gram72.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram70_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram72_run (by decide +kernel)

def box27919_0_gram70 : Tree 12 := .split 3 0x534154714371 3 7 (73155953377515) box27919_0_gram71 box27919_0_gram72
private theorem box27919_0_gram70_checked : box27919_0_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram69_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram70_run box27919_0_gram70_left_eq box27919_0_gram70_right_eq box27919_0_gram71_checked box27919_0_gram72_checked

private def box27919_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram69_right.bind (run row27919Orientation.signs 6 0x987191738173975354715371))).map Grid.toRows)
private def box27919_0_gram73_run0 : Option (Grid 12) := box27919_0_gram73_run0Rows.map Grid.ofRows
private theorem box27919_0_gram73_run0_eq : (box27919_0_gram69_right.bind (run row27919Orientation.signs 6 0x987191738173975354715371)) = box27919_0_gram73_run0 := by decide +kernel

private theorem box27919_0_gram73_run : box27919_0_gram69_right.bind (run row27919Orientation.signs 6 0x987191738173975354715371) = box27919_0_gram73_run0 :=
  box27919_0_gram73_run0_eq

private def box27919_0_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram73_run0 0 0 3 7 (73155953377515) false).map Grid.toRows)
private def box27919_0_gram73_left : Option (Grid 12) := box27919_0_gram73_leftRows.map Grid.ofRows
private theorem box27919_0_gram73_left_eq : splitChild? row27919Orientation.signs box27919_0_gram73_run0 0 0 3 7 (73155953377515) false = box27919_0_gram73_left := by decide +kernel

private def box27919_0_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram73_run0 0 0 3 7 (73155953377515) true).map Grid.toRows)
private def box27919_0_gram73_right : Option (Grid 12) := box27919_0_gram73_rightRows.map Grid.ofRows
private theorem box27919_0_gram73_right_eq : splitChild? row27919Orientation.signs box27919_0_gram73_run0 0 0 3 7 (73155953377515) true = box27919_0_gram73_right := by decide +kernel

private def box27919_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram73_left.bind (run row27919Orientation.signs 18 0xa953a352a5323271213032a5a395a574a791a19452739173975394535341327043717031))).map Grid.toRows)
private def box27919_0_gram74_run0 : Option (Grid 12) := box27919_0_gram74_run0Rows.map Grid.ofRows
private theorem box27919_0_gram74_run0_eq : (box27919_0_gram73_left.bind (run row27919Orientation.signs 18 0xa953a352a5323271213032a5a395a574a791a19452739173975394535341327043717031)) = box27919_0_gram74_run0 := by decide +kernel

private theorem box27919_0_gram74_run : box27919_0_gram73_left.bind (run row27919Orientation.signs 18 0xa953a352a5323271213032a5a395a574a791a19452739173975394535341327043717031) = box27919_0_gram74_run0 :=
  box27919_0_gram74_run0_eq

def box27919_0_gram74 : Tree 12 := .close 18 0xa953a352a5323271213032a5a395a574a791a19452739173975394535341327043717031
private theorem box27919_0_gram74_checked : box27919_0_gram74.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram73_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram74_run (by decide +kernel)

private def box27919_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram73_right.bind (run row27919Orientation.signs 22 0x732032a5a395a574a793a593a352a574a791a194527391739753945353413270978398739753537143717031))).map Grid.toRows)
private def box27919_0_gram75_run0 : Option (Grid 12) := box27919_0_gram75_run0Rows.map Grid.ofRows
private theorem box27919_0_gram75_run0_eq : (box27919_0_gram73_right.bind (run row27919Orientation.signs 22 0x732032a5a395a574a793a593a352a574a791a194527391739753945353413270978398739753537143717031)) = box27919_0_gram75_run0 := by decide +kernel

private theorem box27919_0_gram75_run : box27919_0_gram73_right.bind (run row27919Orientation.signs 22 0x732032a5a395a574a793a593a352a574a791a194527391739753945353413270978398739753537143717031) = box27919_0_gram75_run0 :=
  box27919_0_gram75_run0_eq

def box27919_0_gram75 : Tree 12 := .close 22 0x732032a5a395a574a793a593a352a574a791a194527391739753945353413270978398739753537143717031
private theorem box27919_0_gram75_checked : box27919_0_gram75.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram73_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram75_run (by decide +kernel)

def box27919_0_gram73 : Tree 12 := .split 6 0x987191738173975354715371 3 7 (73155953377515) box27919_0_gram74 box27919_0_gram75
private theorem box27919_0_gram73_checked : box27919_0_gram73.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram69_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram73_run box27919_0_gram73_left_eq box27919_0_gram73_right_eq box27919_0_gram74_checked box27919_0_gram75_checked

def box27919_0_gram69 : Tree 12 := .split 4 0x9475975397834375 1 7 (-73155953377515) box27919_0_gram70 box27919_0_gram73
private theorem box27919_0_gram69_checked : box27919_0_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram68_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram69_run box27919_0_gram69_left_eq box27919_0_gram69_right_eq box27919_0_gram70_checked box27919_0_gram73_checked

private def box27919_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram68_right.bind (run row27919Orientation.signs 5 0x98759783857198539753))).map Grid.toRows)
private def box27919_0_gram76_run0 : Option (Grid 12) := box27919_0_gram76_run0Rows.map Grid.ofRows
private theorem box27919_0_gram76_run0_eq : (box27919_0_gram68_right.bind (run row27919Orientation.signs 5 0x98759783857198539753)) = box27919_0_gram76_run0 := by decide +kernel

private theorem box27919_0_gram76_run : box27919_0_gram68_right.bind (run row27919Orientation.signs 5 0x98759783857198539753) = box27919_0_gram76_run0 :=
  box27919_0_gram76_run0_eq

private def box27919_0_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram76_run0 0 0 1 7 (-73155953377515) false).map Grid.toRows)
private def box27919_0_gram76_left : Option (Grid 12) := box27919_0_gram76_leftRows.map Grid.ofRows
private theorem box27919_0_gram76_left_eq : splitChild? row27919Orientation.signs box27919_0_gram76_run0 0 0 1 7 (-73155953377515) false = box27919_0_gram76_left := by decide +kernel

private def box27919_0_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram76_run0 0 0 1 7 (-73155953377515) true).map Grid.toRows)
private def box27919_0_gram76_right : Option (Grid 12) := box27919_0_gram76_rightRows.map Grid.ofRows
private theorem box27919_0_gram76_right_eq : splitChild? row27919Orientation.signs box27919_0_gram76_run0 0 0 1 7 (-73155953377515) true = box27919_0_gram76_right := by decide +kernel

private def box27919_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram76_left.bind (run row27919Orientation.signs 9 0x321021303210213043755471537182713271))).map Grid.toRows)
private def box27919_0_gram77_run0 : Option (Grid 12) := box27919_0_gram77_run0Rows.map Grid.ofRows
private theorem box27919_0_gram77_run0_eq : (box27919_0_gram76_left.bind (run row27919Orientation.signs 9 0x321021303210213043755471537182713271)) = box27919_0_gram77_run0 := by decide +kernel

private theorem box27919_0_gram77_run : box27919_0_gram76_left.bind (run row27919Orientation.signs 9 0x321021303210213043755471537182713271) = box27919_0_gram77_run0 :=
  box27919_0_gram77_run0_eq

private def box27919_0_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram77_run0 0 0 3 7 (96974383498957) false).map Grid.toRows)
private def box27919_0_gram77_left : Option (Grid 12) := box27919_0_gram77_leftRows.map Grid.ofRows
private theorem box27919_0_gram77_left_eq : splitChild? row27919Orientation.signs box27919_0_gram77_run0 0 0 3 7 (96974383498957) false = box27919_0_gram77_left := by decide +kernel

private def box27919_0_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram77_run0 0 0 3 7 (96974383498957) true).map Grid.toRows)
private def box27919_0_gram77_right : Option (Grid 12) := box27919_0_gram77_rightRows.map Grid.ofRows
private theorem box27919_0_gram77_right_eq : splitChild? row27919Orientation.signs box27919_0_gram77_run0 0 0 3 7 (96974383498957) true = box27919_0_gram77_right := by decide +kernel

private def box27919_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram77_left.bind (run row27919Orientation.signs 24 0x827182616180218082606182608280628271218061848062827121806084847182714031218082738173807343717031))).map Grid.toRows)
private def box27919_0_gram78_run0 : Option (Grid 12) := box27919_0_gram78_run0Rows.map Grid.ofRows
private theorem box27919_0_gram78_run0_eq : (box27919_0_gram77_left.bind (run row27919Orientation.signs 24 0x827182616180218082606182608280628271218061848062827121806084847182714031218082738173807343717031)) = box27919_0_gram78_run0 := by decide +kernel

private theorem box27919_0_gram78_run : box27919_0_gram77_left.bind (run row27919Orientation.signs 24 0x827182616180218082606182608280628271218061848062827121806084847182714031218082738173807343717031) = box27919_0_gram78_run0 :=
  box27919_0_gram78_run0_eq

def box27919_0_gram78 : Tree 12 := .close 24 0x827182616180218082606182608280628271218061848062827121806084847182714031218082738173807343717031
private theorem box27919_0_gram78_checked : box27919_0_gram78.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram77_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram78_run (by decide +kernel)

private def box27919_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram77_right.bind (run row27919Orientation.signs 16 0x2086608280628271213032106084847140312180827381738073437132717031))).map Grid.toRows)
private def box27919_0_gram79_run0 : Option (Grid 12) := box27919_0_gram79_run0Rows.map Grid.ofRows
private theorem box27919_0_gram79_run0_eq : (box27919_0_gram77_right.bind (run row27919Orientation.signs 16 0x2086608280628271213032106084847140312180827381738073437132717031)) = box27919_0_gram79_run0 := by decide +kernel

private theorem box27919_0_gram79_run : box27919_0_gram77_right.bind (run row27919Orientation.signs 16 0x2086608280628271213032106084847140312180827381738073437132717031) = box27919_0_gram79_run0 :=
  box27919_0_gram79_run0_eq

def box27919_0_gram79 : Tree 12 := .close 16 0x2086608280628271213032106084847140312180827381738073437132717031
private theorem box27919_0_gram79_checked : box27919_0_gram79.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram77_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram79_run (by decide +kernel)

def box27919_0_gram77 : Tree 12 := .split 9 0x321021303210213043755471537182713271 3 7 (96974383498957) box27919_0_gram78 box27919_0_gram79
private theorem box27919_0_gram77_checked : box27919_0_gram77.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram76_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram77_run box27919_0_gram77_left_eq box27919_0_gram77_right_eq box27919_0_gram78_checked box27919_0_gram79_checked

private def box27919_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram76_right.bind (run row27919Orientation.signs 7 0x4031437132704375547153717031))).map Grid.toRows)
private def box27919_0_gram80_run0 : Option (Grid 12) := box27919_0_gram80_run0Rows.map Grid.ofRows
private theorem box27919_0_gram80_run0_eq : (box27919_0_gram76_right.bind (run row27919Orientation.signs 7 0x4031437132704375547153717031)) = box27919_0_gram80_run0 := by decide +kernel

private theorem box27919_0_gram80_run : box27919_0_gram76_right.bind (run row27919Orientation.signs 7 0x4031437132704375547153717031) = box27919_0_gram80_run0 :=
  box27919_0_gram80_run0_eq

private def box27919_0_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram80_run0 0 0 3 7 (96974383498957) false).map Grid.toRows)
private def box27919_0_gram80_left : Option (Grid 12) := box27919_0_gram80_leftRows.map Grid.ofRows
private theorem box27919_0_gram80_left_eq : splitChild? row27919Orientation.signs box27919_0_gram80_run0 0 0 3 7 (96974383498957) false = box27919_0_gram80_left := by decide +kernel

private def box27919_0_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram80_run0 0 0 3 7 (96974383498957) true).map Grid.toRows)
private def box27919_0_gram80_right : Option (Grid 12) := box27919_0_gram80_rightRows.map Grid.ofRows
private theorem box27919_0_gram80_right_eq : splitChild? row27919Orientation.signs box27919_0_gram80_run0 0 0 3 7 (96974383498957) true = box27919_0_gram80_right := by decide +kernel

private def box27919_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram80_left.bind (run row27919Orientation.signs 32 0x328632a5a395a574a7646482638263727632a79164816371a1866184618263728271648021807620a8b961b5b1756084917365828471827153414031428021803270b785978398738573827381738073975360725371437182717031))).map Grid.toRows)
private def box27919_0_gram81_run0 : Option (Grid 12) := box27919_0_gram81_run0Rows.map Grid.ofRows
private theorem box27919_0_gram81_run0_eq : (box27919_0_gram80_left.bind (run row27919Orientation.signs 32 0x328632a5a395a574a7646482638263727632a79164816371a1866184618263728271648021807620a8b961b5b1756084917365828471827153414031428021803270b785978398738573827381738073975360725371437182717031)) = box27919_0_gram81_run0 := by decide +kernel

private def box27919_0_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram81_run0.bind (run row27919Orientation.signs 14 0x328632a5a395a574a7646482638263727632a79164816371a1866184))).map Grid.toRows)
private def box27919_0_gram81_run32 : Option (Grid 12) := box27919_0_gram81_run32Rows.map Grid.ofRows
private theorem box27919_0_gram81_run32_eq : (box27919_0_gram81_run0.bind (run row27919Orientation.signs 14 0x328632a5a395a574a7646482638263727632a79164816371a1866184)) = box27919_0_gram81_run32 := by decide +kernel

private theorem box27919_0_gram81_run : box27919_0_gram80_left.bind (run row27919Orientation.signs 46 0x328632a5a395a574a7646482638263727632a79164816371a1866184618263728271648021807620a8b961b5b1756084917365828471827153414031428021803270b785978398738573827381738073975360725371437182717031) = box27919_0_gram81_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x328632a5a395a574a7646482638263727632a79164816371a1866184618263728271648021807620a8b961b5b1756084917365828471827153414031428021803270b785978398738573827381738073975360725371437182717031 box27919_0_gram81_run0_eq (box27919_0_gram81_run32_eq)

def box27919_0_gram81 : Tree 12 := .close 46 0x328632a5a395a574a7646482638263727632a79164816371a1866184618263728271648021807620a8b961b5b1756084917365828471827153414031428021803270b785978398738573827381738073975360725371437182717031
private theorem box27919_0_gram81_checked : box27919_0_gram81.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram80_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram81_run (by decide +kernel)

private def box27919_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram80_right.bind (run row27919Orientation.signs 15 0x608260728271218070838062827121806084827381738073827132717031))).map Grid.toRows)
private def box27919_0_gram82_run0 : Option (Grid 12) := box27919_0_gram82_run0Rows.map Grid.ofRows
private theorem box27919_0_gram82_run0_eq : (box27919_0_gram80_right.bind (run row27919Orientation.signs 15 0x608260728271218070838062827121806084827381738073827132717031)) = box27919_0_gram82_run0 := by decide +kernel

private theorem box27919_0_gram82_run : box27919_0_gram80_right.bind (run row27919Orientation.signs 15 0x608260728271218070838062827121806084827381738073827132717031) = box27919_0_gram82_run0 :=
  box27919_0_gram82_run0_eq

def box27919_0_gram82 : Tree 12 := .close 15 0x608260728271218070838062827121806084827381738073827132717031
private theorem box27919_0_gram82_checked : box27919_0_gram82.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram80_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram82_run (by decide +kernel)

def box27919_0_gram80 : Tree 12 := .split 7 0x4031437132704375547153717031 3 7 (96974383498957) box27919_0_gram81 box27919_0_gram82
private theorem box27919_0_gram80_checked : box27919_0_gram80.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram76_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram80_run box27919_0_gram80_left_eq box27919_0_gram80_right_eq box27919_0_gram81_checked box27919_0_gram82_checked

def box27919_0_gram76 : Tree 12 := .split 5 0x98759783857198539753 1 7 (-73155953377515) box27919_0_gram77 box27919_0_gram80
private theorem box27919_0_gram76_checked : box27919_0_gram76.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram68_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram76_run box27919_0_gram76_left_eq box27919_0_gram76_right_eq box27919_0_gram77_checked box27919_0_gram80_checked

def box27919_0_gram68 : Tree 12 := .split 2 0x85415471 3 7 (85065168438236) box27919_0_gram69 box27919_0_gram76
private theorem box27919_0_gram68_checked : box27919_0_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram54_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram68_run box27919_0_gram68_left_eq box27919_0_gram68_right_eq box27919_0_gram69_checked box27919_0_gram76_checked

def box27919_0_gram54 : Tree 12 := .split 0 0x0 1 7 (-85065168438236) box27919_0_gram55 box27919_0_gram68
private theorem box27919_0_gram54_checked : box27919_0_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram54_run box27919_0_gram54_left_eq box27919_0_gram54_right_eq box27919_0_gram55_checked box27919_0_gram68_checked

def box27919_0_gram26 : Tree 12 := .split 0 0x0 3 7 (61246738316794) box27919_0_gram27 box27919_0_gram54
theorem box27919_0_gram26_checked : box27919_0_gram26.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram25_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram26_run box27919_0_gram26_left_eq box27919_0_gram26_right_eq box27919_0_gram27_checked box27919_0_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
