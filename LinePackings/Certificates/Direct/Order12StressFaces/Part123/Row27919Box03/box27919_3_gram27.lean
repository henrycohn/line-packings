module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.Bounds

/-! # Gram checks for row 27919 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram26_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_3_gram27_run0 : Option (Grid 12) := box27919_3_gram27_run0Rows.map Grid.ofRows
private theorem box27919_3_gram27_run0_eq : (box27919_3_gram26_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_3_gram27_run0 := by decide +kernel

private theorem box27919_3_gram27_run : box27919_3_gram26_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_3_gram27_run0 :=
  box27919_3_gram27_run0_eq

private def box27919_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram27_run0 0 0 1 7 (-87492275760244) false).map Grid.toRows)
private def box27919_3_gram27_left : Option (Grid 12) := box27919_3_gram27_leftRows.map Grid.ofRows
private theorem box27919_3_gram27_left_eq : splitChild? row27919Orientation.signs box27919_3_gram27_run0 0 0 1 7 (-87492275760244) false = box27919_3_gram27_left := by decide +kernel

private def box27919_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram27_run0 0 0 1 7 (-87492275760244) true).map Grid.toRows)
private def box27919_3_gram27_right : Option (Grid 12) := box27919_3_gram27_rightRows.map Grid.ofRows
private theorem box27919_3_gram27_right_eq : splitChild? row27919Orientation.signs box27919_3_gram27_run0 0 0 1 7 (-87492275760244) true = box27919_3_gram27_right := by decide +kernel

private def box27919_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram27_left.bind (run row27919Orientation.signs 3 0x945043755471))).map Grid.toRows)
private def box27919_3_gram28_run0 : Option (Grid 12) := box27919_3_gram28_run0Rows.map Grid.ofRows
private theorem box27919_3_gram28_run0_eq : (box27919_3_gram27_left.bind (run row27919Orientation.signs 3 0x945043755471)) = box27919_3_gram28_run0 := by decide +kernel

private theorem box27919_3_gram28_run : box27919_3_gram27_left.bind (run row27919Orientation.signs 3 0x945043755471) = box27919_3_gram28_run0 :=
  box27919_3_gram28_run0_eq

private def box27919_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram28_run0 0 0 3 7 (40382935357842) false).map Grid.toRows)
private def box27919_3_gram28_left : Option (Grid 12) := box27919_3_gram28_leftRows.map Grid.ofRows
private theorem box27919_3_gram28_left_eq : splitChild? row27919Orientation.signs box27919_3_gram28_run0 0 0 3 7 (40382935357842) false = box27919_3_gram28_left := by decide +kernel

private def box27919_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram28_run0 0 0 3 7 (40382935357842) true).map Grid.toRows)
private def box27919_3_gram28_right : Option (Grid 12) := box27919_3_gram28_rightRows.map Grid.ofRows
private theorem box27919_3_gram28_right_eq : splitChild? row27919Orientation.signs box27919_3_gram28_run0 0 0 3 7 (40382935357842) true = box27919_3_gram28_right := by decide +kernel

private theorem box27919_3_gram29_run : box27919_3_gram28_left.bind (run row27919Orientation.signs 0 0x0) = box27919_3_gram28_left :=
  run_from_zero row27919Orientation.signs 0 box27919_3_gram28_left

private def box27919_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram28_left 0 0 1 7 (-99269610860844) false).map Grid.toRows)
private def box27919_3_gram29_left : Option (Grid 12) := box27919_3_gram29_leftRows.map Grid.ofRows
private theorem box27919_3_gram29_left_eq : splitChild? row27919Orientation.signs box27919_3_gram28_left 0 0 1 7 (-99269610860844) false = box27919_3_gram29_left := by decide +kernel

private def box27919_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram28_left 0 0 1 7 (-99269610860844) true).map Grid.toRows)
private def box27919_3_gram29_right : Option (Grid 12) := box27919_3_gram29_rightRows.map Grid.ofRows
private theorem box27919_3_gram29_right_eq : splitChild? row27919Orientation.signs box27919_3_gram28_left 0 0 1 7 (-99269610860844) true = box27919_3_gram29_right := by decide +kernel

private def box27919_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram29_left.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_3_gram30_run0 : Option (Grid 12) := box27919_3_gram30_run0Rows.map Grid.ofRows
private theorem box27919_3_gram30_run0_eq : (box27919_3_gram29_left.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_3_gram30_run0 := by decide +kernel

private theorem box27919_3_gram30_run : box27919_3_gram29_left.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_3_gram30_run0 :=
  box27919_3_gram30_run0_eq

private def box27919_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram30_run0 0 0 3 7 (28605600257242) false).map Grid.toRows)
private def box27919_3_gram30_left : Option (Grid 12) := box27919_3_gram30_leftRows.map Grid.ofRows
private theorem box27919_3_gram30_left_eq : splitChild? row27919Orientation.signs box27919_3_gram30_run0 0 0 3 7 (28605600257242) false = box27919_3_gram30_left := by decide +kernel

private def box27919_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram30_run0 0 0 3 7 (28605600257242) true).map Grid.toRows)
private def box27919_3_gram30_right : Option (Grid 12) := box27919_3_gram30_rightRows.map Grid.ofRows
private theorem box27919_3_gram30_right_eq : splitChild? row27919Orientation.signs box27919_3_gram30_run0 0 0 3 7 (28605600257242) true = box27919_3_gram30_right := by decide +kernel

private def box27919_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram30_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975394537031))).map Grid.toRows)
private def box27919_3_gram31_run0 : Option (Grid 12) := box27919_3_gram31_run0Rows.map Grid.ofRows
private theorem box27919_3_gram31_run0_eq : (box27919_3_gram30_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975394537031)) = box27919_3_gram31_run0 := by decide +kernel

private theorem box27919_3_gram31_run : box27919_3_gram30_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975394537031) = box27919_3_gram31_run0 :=
  box27919_3_gram31_run0_eq

def box27919_3_gram31 : Tree 12 := .close 11 0x32a5a395a5745273a7913270a1949173975394537031
private theorem box27919_3_gram31_checked : box27919_3_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram31_run (by decide +kernel)

private def box27919_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram30_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_3_gram32_run0 : Option (Grid 12) := box27919_3_gram32_run0Rows.map Grid.ofRows
private theorem box27919_3_gram32_run0_eq : (box27919_3_gram30_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739753945343717031)) = box27919_3_gram32_run0 := by decide +kernel

private theorem box27919_3_gram32_run : box27919_3_gram30_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739753945343717031) = box27919_3_gram32_run0 :=
  box27919_3_gram32_run0_eq

def box27919_3_gram32 : Tree 12 := .close 13 0x32a5a395a5745273a79153413270a19491739753945343717031
private theorem box27919_3_gram32_checked : box27919_3_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram32_run (by decide +kernel)

def box27919_3_gram30 : Tree 12 := .split 3 0x534154714371 3 7 (28605600257242) box27919_3_gram31 box27919_3_gram32
private theorem box27919_3_gram30_checked : box27919_3_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram30_run box27919_3_gram30_left_eq box27919_3_gram30_right_eq box27919_3_gram31_checked box27919_3_gram32_checked

private def box27919_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram29_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_3_gram33_run0 : Option (Grid 12) := box27919_3_gram33_run0Rows.map Grid.ofRows
private theorem box27919_3_gram33_run0_eq : (box27919_3_gram29_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_3_gram33_run0 := by decide +kernel

private theorem box27919_3_gram33_run : box27919_3_gram29_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_3_gram33_run0 :=
  box27919_3_gram33_run0_eq

private def box27919_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram33_run0 0 0 3 7 (28605600257242) false).map Grid.toRows)
private def box27919_3_gram33_left : Option (Grid 12) := box27919_3_gram33_leftRows.map Grid.ofRows
private theorem box27919_3_gram33_left_eq : splitChild? row27919Orientation.signs box27919_3_gram33_run0 0 0 3 7 (28605600257242) false = box27919_3_gram33_left := by decide +kernel

private def box27919_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram33_run0 0 0 3 7 (28605600257242) true).map Grid.toRows)
private def box27919_3_gram33_right : Option (Grid 12) := box27919_3_gram33_rightRows.map Grid.ofRows
private theorem box27919_3_gram33_right_eq : splitChild? row27919Orientation.signs box27919_3_gram33_run0 0 0 3 7 (28605600257242) true = box27919_3_gram33_right := by decide +kernel

private def box27919_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram33_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975394537031))).map Grid.toRows)
private def box27919_3_gram34_run0 : Option (Grid 12) := box27919_3_gram34_run0Rows.map Grid.ofRows
private theorem box27919_3_gram34_run0_eq : (box27919_3_gram33_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975394537031)) = box27919_3_gram34_run0 := by decide +kernel

private theorem box27919_3_gram34_run : box27919_3_gram33_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975394537031) = box27919_3_gram34_run0 :=
  box27919_3_gram34_run0_eq

def box27919_3_gram34 : Tree 12 := .close 11 0x32a5a395a5745273a7913270a1949173975394537031
private theorem box27919_3_gram34_checked : box27919_3_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram33_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram34_run (by decide +kernel)

private def box27919_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram33_right.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_3_gram35_run0 : Option (Grid 12) := box27919_3_gram35_run0Rows.map Grid.ofRows
private theorem box27919_3_gram35_run0_eq : (box27919_3_gram33_right.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031)) = box27919_3_gram35_run0 := by decide +kernel

private theorem box27919_3_gram35_run : box27919_3_gram33_right.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031) = box27919_3_gram35_run0 :=
  box27919_3_gram35_run0_eq

def box27919_3_gram35 : Tree 12 := .close 12 0x32a5a395a5745273a7913270a19491739753945343717031
private theorem box27919_3_gram35_checked : box27919_3_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram33_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram35_run (by decide +kernel)

def box27919_3_gram33 : Tree 12 := .split 3 0x534154714371 3 7 (28605600257242) box27919_3_gram34 box27919_3_gram35
private theorem box27919_3_gram33_checked : box27919_3_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram33_run box27919_3_gram33_left_eq box27919_3_gram33_right_eq box27919_3_gram34_checked box27919_3_gram35_checked

def box27919_3_gram29 : Tree 12 := .split 0 0x0 1 7 (-99269610860844) box27919_3_gram30 box27919_3_gram33
private theorem box27919_3_gram29_checked : box27919_3_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram29_run box27919_3_gram29_left_eq box27919_3_gram29_right_eq box27919_3_gram30_checked box27919_3_gram33_checked

private theorem box27919_3_gram36_run : box27919_3_gram28_right.bind (run row27919Orientation.signs 0 0x0) = box27919_3_gram28_right :=
  run_from_zero row27919Orientation.signs 0 box27919_3_gram28_right

private def box27919_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram28_right 0 0 1 7 (-99269610860844) false).map Grid.toRows)
private def box27919_3_gram36_left : Option (Grid 12) := box27919_3_gram36_leftRows.map Grid.ofRows
private theorem box27919_3_gram36_left_eq : splitChild? row27919Orientation.signs box27919_3_gram28_right 0 0 1 7 (-99269610860844) false = box27919_3_gram36_left := by decide +kernel

private def box27919_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram28_right 0 0 1 7 (-99269610860844) true).map Grid.toRows)
private def box27919_3_gram36_right : Option (Grid 12) := box27919_3_gram36_rightRows.map Grid.ofRows
private theorem box27919_3_gram36_right_eq : splitChild? row27919Orientation.signs box27919_3_gram28_right 0 0 1 7 (-99269610860844) true = box27919_3_gram36_right := by decide +kernel

private def box27919_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram36_left.bind (run row27919Orientation.signs 22 0xa395a543a395a574a791a0414375a394a1945273917397539453915384715341403132708173547143717031))).map Grid.toRows)
private def box27919_3_gram37_run0 : Option (Grid 12) := box27919_3_gram37_run0Rows.map Grid.ofRows
private theorem box27919_3_gram37_run0_eq : (box27919_3_gram36_left.bind (run row27919Orientation.signs 22 0xa395a543a395a574a791a0414375a394a1945273917397539453915384715341403132708173547143717031)) = box27919_3_gram37_run0 := by decide +kernel

private theorem box27919_3_gram37_run : box27919_3_gram36_left.bind (run row27919Orientation.signs 22 0xa395a543a395a574a791a0414375a394a1945273917397539453915384715341403132708173547143717031) = box27919_3_gram37_run0 :=
  box27919_3_gram37_run0_eq

private def box27919_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram37_run0 0 0 3 7 (52160270458442) false).map Grid.toRows)
private def box27919_3_gram37_left : Option (Grid 12) := box27919_3_gram37_leftRows.map Grid.ofRows
private theorem box27919_3_gram37_left_eq : splitChild? row27919Orientation.signs box27919_3_gram37_run0 0 0 3 7 (52160270458442) false = box27919_3_gram37_left := by decide +kernel

private def box27919_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram37_run0 0 0 3 7 (52160270458442) true).map Grid.toRows)
private def box27919_3_gram37_right : Option (Grid 12) := box27919_3_gram37_rightRows.map Grid.ofRows
private theorem box27919_3_gram37_right_eq : splitChild? row27919Orientation.signs box27919_3_gram37_run0 0 0 3 7 (52160270458442) true = box27919_3_gram37_right := by decide +kernel

private def box27919_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram37_left.bind (run row27919Orientation.signs 12 0xa593a352a53253413270a395a5745273a753a54343717031))).map Grid.toRows)
private def box27919_3_gram38_run0 : Option (Grid 12) := box27919_3_gram38_run0Rows.map Grid.ofRows
private theorem box27919_3_gram38_run0_eq : (box27919_3_gram37_left.bind (run row27919Orientation.signs 12 0xa593a352a53253413270a395a5745273a753a54343717031)) = box27919_3_gram38_run0 := by decide +kernel

private theorem box27919_3_gram38_run : box27919_3_gram37_left.bind (run row27919Orientation.signs 12 0xa593a352a53253413270a395a5745273a753a54343717031) = box27919_3_gram38_run0 :=
  box27919_3_gram38_run0_eq

def box27919_3_gram38 : Tree 12 := .close 12 0xa593a352a53253413270a395a5745273a753a54343717031
private theorem box27919_3_gram38_checked : box27919_3_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram38_run (by decide +kernel)

private def box27919_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram37_right.bind (run row27919Orientation.signs 32 0xa0323271a231a321a1302130a32032a5a395a095a174527390735073a7539753a253a543a062a352a532534150213270213032a5a395608452738073a253a5434371327170313270))).map Grid.toRows)
private def box27919_3_gram39_run0 : Option (Grid 12) := box27919_3_gram39_run0Rows.map Grid.ofRows
private theorem box27919_3_gram39_run0_eq : (box27919_3_gram37_right.bind (run row27919Orientation.signs 32 0xa0323271a231a321a1302130a32032a5a395a095a174527390735073a7539753a253a543a062a352a532534150213270213032a5a395608452738073a253a5434371327170313270)) = box27919_3_gram39_run0 := by decide +kernel

private def box27919_3_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram39_run0.bind (run row27919Orientation.signs 4 0xa0323271a231a321))).map Grid.toRows)
private def box27919_3_gram39_run32 : Option (Grid 12) := box27919_3_gram39_run32Rows.map Grid.ofRows
private theorem box27919_3_gram39_run32_eq : (box27919_3_gram39_run0.bind (run row27919Orientation.signs 4 0xa0323271a231a321)) = box27919_3_gram39_run32 := by decide +kernel

private theorem box27919_3_gram39_run : box27919_3_gram37_right.bind (run row27919Orientation.signs 36 0xa0323271a231a321a1302130a32032a5a395a095a174527390735073a7539753a253a543a062a352a532534150213270213032a5a395608452738073a253a5434371327170313270) = box27919_3_gram39_run32 :=
  run_from_eq row27919Orientation.signs 32 4 0xa0323271a231a321a1302130a32032a5a395a095a174527390735073a7539753a253a543a062a352a532534150213270213032a5a395608452738073a253a5434371327170313270 box27919_3_gram39_run0_eq (box27919_3_gram39_run32_eq)

def box27919_3_gram39 : Tree 12 := .close 36 0xa0323271a231a321a1302130a32032a5a395a095a174527390735073a7539753a253a543a062a352a532534150213270213032a5a395608452738073a253a5434371327170313270
private theorem box27919_3_gram39_checked : box27919_3_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram37_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram39_run (by decide +kernel)

def box27919_3_gram37 : Tree 12 := .split 22 0xa395a543a395a574a791a0414375a394a1945273917397539453915384715341403132708173547143717031 3 7 (52160270458442) box27919_3_gram38 box27919_3_gram39
private theorem box27919_3_gram37_checked : box27919_3_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram36_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram37_run box27919_3_gram37_left_eq box27919_3_gram37_right_eq box27919_3_gram38_checked box27919_3_gram39_checked

private def box27919_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram36_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_3_gram40_run0 : Option (Grid 12) := box27919_3_gram40_run0Rows.map Grid.ofRows
private theorem box27919_3_gram40_run0_eq : (box27919_3_gram36_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_3_gram40_run0 := by decide +kernel

private theorem box27919_3_gram40_run : box27919_3_gram36_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_3_gram40_run0 :=
  box27919_3_gram40_run0_eq

private def box27919_3_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram40_run0 0 0 3 7 (52160270458442) false).map Grid.toRows)
private def box27919_3_gram40_left : Option (Grid 12) := box27919_3_gram40_leftRows.map Grid.ofRows
private theorem box27919_3_gram40_left_eq : splitChild? row27919Orientation.signs box27919_3_gram40_run0 0 0 3 7 (52160270458442) false = box27919_3_gram40_left := by decide +kernel

private def box27919_3_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram40_run0 0 0 3 7 (52160270458442) true).map Grid.toRows)
private def box27919_3_gram40_right : Option (Grid 12) := box27919_3_gram40_rightRows.map Grid.ofRows
private theorem box27919_3_gram40_right_eq : splitChild? row27919Orientation.signs box27919_3_gram40_run0 0 0 3 7 (52160270458442) true = box27919_3_gram40_right := by decide +kernel

private def box27919_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram40_left.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_3_gram41_run0 : Option (Grid 12) := box27919_3_gram41_run0Rows.map Grid.ofRows
private theorem box27919_3_gram41_run0_eq : (box27919_3_gram40_left.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031)) = box27919_3_gram41_run0 := by decide +kernel

private theorem box27919_3_gram41_run : box27919_3_gram40_left.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031) = box27919_3_gram41_run0 :=
  box27919_3_gram41_run0_eq

def box27919_3_gram41 : Tree 12 := .close 12 0x32a5a395a5745273a7913270a19491739753945343717031
private theorem box27919_3_gram41_checked : box27919_3_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram40_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram41_run (by decide +kernel)

private def box27919_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram40_right.bind (run row27919Orientation.signs 18 0xa1323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_3_gram42_run0 : Option (Grid 12) := box27919_3_gram42_run0Rows.map Grid.ofRows
private theorem box27919_3_gram42_run0_eq : (box27919_3_gram40_right.bind (run row27919Orientation.signs 18 0xa1323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031)) = box27919_3_gram42_run0 := by decide +kernel

private theorem box27919_3_gram42_run : box27919_3_gram40_right.bind (run row27919Orientation.signs 18 0xa1323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031) = box27919_3_gram42_run0 :=
  box27919_3_gram42_run0_eq

def box27919_3_gram42 : Tree 12 := .close 18 0xa1323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031
private theorem box27919_3_gram42_checked : box27919_3_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram40_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram42_run (by decide +kernel)

def box27919_3_gram40 : Tree 12 := .split 3 0x534154714371 3 7 (52160270458442) box27919_3_gram41 box27919_3_gram42
private theorem box27919_3_gram40_checked : box27919_3_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram36_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram40_run box27919_3_gram40_left_eq box27919_3_gram40_right_eq box27919_3_gram41_checked box27919_3_gram42_checked

def box27919_3_gram36 : Tree 12 := .split 0 0x0 1 7 (-99269610860844) box27919_3_gram37 box27919_3_gram40
private theorem box27919_3_gram36_checked : box27919_3_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram36_run box27919_3_gram36_left_eq box27919_3_gram36_right_eq box27919_3_gram37_checked box27919_3_gram40_checked

def box27919_3_gram28 : Tree 12 := .split 3 0x945043755471 3 7 (40382935357842) box27919_3_gram29 box27919_3_gram36
private theorem box27919_3_gram28_checked : box27919_3_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram28_run box27919_3_gram28_left_eq box27919_3_gram28_right_eq box27919_3_gram29_checked box27919_3_gram36_checked

private def box27919_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram27_right.bind (run row27919Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27919_3_gram43_run0 : Option (Grid 12) := box27919_3_gram43_run0Rows.map Grid.ofRows
private theorem box27919_3_gram43_run0_eq : (box27919_3_gram27_right.bind (run row27919Orientation.signs 2 0x43755471)) = box27919_3_gram43_run0 := by decide +kernel

private theorem box27919_3_gram43_run : box27919_3_gram27_right.bind (run row27919Orientation.signs 2 0x43755471) = box27919_3_gram43_run0 :=
  box27919_3_gram43_run0_eq

private def box27919_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram43_run0 0 0 3 7 (40382935357842) false).map Grid.toRows)
private def box27919_3_gram43_left : Option (Grid 12) := box27919_3_gram43_leftRows.map Grid.ofRows
private theorem box27919_3_gram43_left_eq : splitChild? row27919Orientation.signs box27919_3_gram43_run0 0 0 3 7 (40382935357842) false = box27919_3_gram43_left := by decide +kernel

private def box27919_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram43_run0 0 0 3 7 (40382935357842) true).map Grid.toRows)
private def box27919_3_gram43_right : Option (Grid 12) := box27919_3_gram43_rightRows.map Grid.ofRows
private theorem box27919_3_gram43_right_eq : splitChild? row27919Orientation.signs box27919_3_gram43_run0 0 0 3 7 (40382935357842) true = box27919_3_gram43_right := by decide +kernel

private theorem box27919_3_gram44_run : box27919_3_gram43_left.bind (run row27919Orientation.signs 0 0x0) = box27919_3_gram43_left :=
  run_from_zero row27919Orientation.signs 0 box27919_3_gram43_left

private def box27919_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram43_left 0 0 1 7 (-75714940659644) false).map Grid.toRows)
private def box27919_3_gram44_left : Option (Grid 12) := box27919_3_gram44_leftRows.map Grid.ofRows
private theorem box27919_3_gram44_left_eq : splitChild? row27919Orientation.signs box27919_3_gram43_left 0 0 1 7 (-75714940659644) false = box27919_3_gram44_left := by decide +kernel

private def box27919_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram43_left 0 0 1 7 (-75714940659644) true).map Grid.toRows)
private def box27919_3_gram44_right : Option (Grid 12) := box27919_3_gram44_rightRows.map Grid.ofRows
private theorem box27919_3_gram44_right_eq : splitChild? row27919Orientation.signs box27919_3_gram43_left 0 0 1 7 (-75714940659644) true = box27919_3_gram44_right := by decide +kernel

private def box27919_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram44_left.bind (run row27919Orientation.signs 8 0x94503250905353415041403154714371))).map Grid.toRows)
private def box27919_3_gram45_run0 : Option (Grid 12) := box27919_3_gram45_run0Rows.map Grid.ofRows
private theorem box27919_3_gram45_run0_eq : (box27919_3_gram44_left.bind (run row27919Orientation.signs 8 0x94503250905353415041403154714371)) = box27919_3_gram45_run0 := by decide +kernel

private theorem box27919_3_gram45_run : box27919_3_gram44_left.bind (run row27919Orientation.signs 8 0x94503250905353415041403154714371) = box27919_3_gram45_run0 :=
  box27919_3_gram45_run0_eq

private def box27919_3_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram45_run0 0 0 3 7 (28605600257242) false).map Grid.toRows)
private def box27919_3_gram45_left : Option (Grid 12) := box27919_3_gram45_leftRows.map Grid.ofRows
private theorem box27919_3_gram45_left_eq : splitChild? row27919Orientation.signs box27919_3_gram45_run0 0 0 3 7 (28605600257242) false = box27919_3_gram45_left := by decide +kernel

private def box27919_3_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram45_run0 0 0 3 7 (28605600257242) true).map Grid.toRows)
private def box27919_3_gram45_right : Option (Grid 12) := box27919_3_gram45_rightRows.map Grid.ofRows
private theorem box27919_3_gram45_right_eq : splitChild? row27919Orientation.signs box27919_3_gram45_run0 0 0 3 7 (28605600257242) true = box27919_3_gram45_right := by decide +kernel

private def box27919_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram45_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913270a19452739173975353717031))).map Grid.toRows)
private def box27919_3_gram46_run0 : Option (Grid 12) := box27919_3_gram46_run0Rows.map Grid.ofRows
private theorem box27919_3_gram46_run0_eq : (box27919_3_gram45_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913270a19452739173975353717031)) = box27919_3_gram46_run0 := by decide +kernel

private theorem box27919_3_gram46_run : box27919_3_gram45_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913270a19452739173975353717031) = box27919_3_gram46_run0 :=
  box27919_3_gram46_run0_eq

def box27919_3_gram46 : Tree 12 := .close 11 0x32a5a395a574a7913270a19452739173975353717031
private theorem box27919_3_gram46_checked : box27919_3_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram45_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram46_run (by decide +kernel)

private def box27919_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram45_right.bind (run row27919Orientation.signs 17 0x92a5a295a574a2749253a7913270425092b6b286a194827352739173975353717031))).map Grid.toRows)
private def box27919_3_gram47_run0 : Option (Grid 12) := box27919_3_gram47_run0Rows.map Grid.ofRows
private theorem box27919_3_gram47_run0_eq : (box27919_3_gram45_right.bind (run row27919Orientation.signs 17 0x92a5a295a574a2749253a7913270425092b6b286a194827352739173975353717031)) = box27919_3_gram47_run0 := by decide +kernel

private theorem box27919_3_gram47_run : box27919_3_gram45_right.bind (run row27919Orientation.signs 17 0x92a5a295a574a2749253a7913270425092b6b286a194827352739173975353717031) = box27919_3_gram47_run0 :=
  box27919_3_gram47_run0_eq

def box27919_3_gram47 : Tree 12 := .close 17 0x92a5a295a574a2749253a7913270425092b6b286a194827352739173975353717031
private theorem box27919_3_gram47_checked : box27919_3_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram45_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram47_run (by decide +kernel)

def box27919_3_gram45 : Tree 12 := .split 8 0x94503250905353415041403154714371 3 7 (28605600257242) box27919_3_gram46 box27919_3_gram47
private theorem box27919_3_gram45_checked : box27919_3_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram44_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram45_run box27919_3_gram45_left_eq box27919_3_gram45_right_eq box27919_3_gram46_checked box27919_3_gram47_checked

private def box27919_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram44_right.bind (run row27919Orientation.signs 13 0x9450325052739053b35253415041403132705471437150717031))).map Grid.toRows)
private def box27919_3_gram48_run0 : Option (Grid 12) := box27919_3_gram48_run0Rows.map Grid.ofRows
private theorem box27919_3_gram48_run0_eq : (box27919_3_gram44_right.bind (run row27919Orientation.signs 13 0x9450325052739053b35253415041403132705471437150717031)) = box27919_3_gram48_run0 := by decide +kernel

private theorem box27919_3_gram48_run : box27919_3_gram44_right.bind (run row27919Orientation.signs 13 0x9450325052739053b35253415041403132705471437150717031) = box27919_3_gram48_run0 :=
  box27919_3_gram48_run0_eq

private def box27919_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram48_run0 0 0 3 7 (28605600257242) false).map Grid.toRows)
private def box27919_3_gram48_left : Option (Grid 12) := box27919_3_gram48_leftRows.map Grid.ofRows
private theorem box27919_3_gram48_left_eq : splitChild? row27919Orientation.signs box27919_3_gram48_run0 0 0 3 7 (28605600257242) false = box27919_3_gram48_left := by decide +kernel

private def box27919_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram48_run0 0 0 3 7 (28605600257242) true).map Grid.toRows)
private def box27919_3_gram48_right : Option (Grid 12) := box27919_3_gram48_rightRows.map Grid.ofRows
private theorem box27919_3_gram48_right_eq : splitChild? row27919Orientation.signs box27919_3_gram48_run0 0 0 3 7 (28605600257242) true = box27919_3_gram48_right := by decide +kernel

private def box27919_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram48_left.bind (run row27919Orientation.signs 15 0x92a5a295a574a2749253a791423192b6a194b28382735273917321739753))).map Grid.toRows)
private def box27919_3_gram49_run0 : Option (Grid 12) := box27919_3_gram49_run0Rows.map Grid.ofRows
private theorem box27919_3_gram49_run0_eq : (box27919_3_gram48_left.bind (run row27919Orientation.signs 15 0x92a5a295a574a2749253a791423192b6a194b28382735273917321739753)) = box27919_3_gram49_run0 := by decide +kernel

private theorem box27919_3_gram49_run : box27919_3_gram48_left.bind (run row27919Orientation.signs 15 0x92a5a295a574a2749253a791423192b6a194b28382735273917321739753) = box27919_3_gram49_run0 :=
  box27919_3_gram49_run0_eq

def box27919_3_gram49 : Tree 12 := .close 15 0x92a5a295a574a2749253a791423192b6a194b28382735273917321739753
private theorem box27919_3_gram49_checked : box27919_3_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram48_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram49_run (by decide +kernel)

private def box27919_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram48_right.bind (run row27919Orientation.signs 18 0x92a5a295a574a2749253a79153414250325092b6a194b283827352739173975353714371))).map Grid.toRows)
private def box27919_3_gram50_run0 : Option (Grid 12) := box27919_3_gram50_run0Rows.map Grid.ofRows
private theorem box27919_3_gram50_run0_eq : (box27919_3_gram48_right.bind (run row27919Orientation.signs 18 0x92a5a295a574a2749253a79153414250325092b6a194b283827352739173975353714371)) = box27919_3_gram50_run0 := by decide +kernel

private theorem box27919_3_gram50_run : box27919_3_gram48_right.bind (run row27919Orientation.signs 18 0x92a5a295a574a2749253a79153414250325092b6a194b283827352739173975353714371) = box27919_3_gram50_run0 :=
  box27919_3_gram50_run0_eq

def box27919_3_gram50 : Tree 12 := .close 18 0x92a5a295a574a2749253a79153414250325092b6a194b283827352739173975353714371
private theorem box27919_3_gram50_checked : box27919_3_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram48_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram50_run (by decide +kernel)

def box27919_3_gram48 : Tree 12 := .split 13 0x9450325052739053b35253415041403132705471437150717031 3 7 (28605600257242) box27919_3_gram49 box27919_3_gram50
private theorem box27919_3_gram48_checked : box27919_3_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram44_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram48_run box27919_3_gram48_left_eq box27919_3_gram48_right_eq box27919_3_gram49_checked box27919_3_gram50_checked

def box27919_3_gram44 : Tree 12 := .split 0 0x0 1 7 (-75714940659644) box27919_3_gram45 box27919_3_gram48
private theorem box27919_3_gram44_checked : box27919_3_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram43_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram44_run box27919_3_gram44_left_eq box27919_3_gram44_right_eq box27919_3_gram45_checked box27919_3_gram48_checked

private def box27919_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram43_right.bind (run row27919Orientation.signs 2 0x94759753))).map Grid.toRows)
private def box27919_3_gram51_run0 : Option (Grid 12) := box27919_3_gram51_run0Rows.map Grid.ofRows
private theorem box27919_3_gram51_run0_eq : (box27919_3_gram43_right.bind (run row27919Orientation.signs 2 0x94759753)) = box27919_3_gram51_run0 := by decide +kernel

private theorem box27919_3_gram51_run : box27919_3_gram43_right.bind (run row27919Orientation.signs 2 0x94759753) = box27919_3_gram51_run0 :=
  box27919_3_gram51_run0_eq

private def box27919_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram51_run0 0 0 1 7 (-75714940659644) false).map Grid.toRows)
private def box27919_3_gram51_left : Option (Grid 12) := box27919_3_gram51_leftRows.map Grid.ofRows
private theorem box27919_3_gram51_left_eq : splitChild? row27919Orientation.signs box27919_3_gram51_run0 0 0 1 7 (-75714940659644) false = box27919_3_gram51_left := by decide +kernel

private def box27919_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram51_run0 0 0 1 7 (-75714940659644) true).map Grid.toRows)
private def box27919_3_gram51_right : Option (Grid 12) := box27919_3_gram51_rightRows.map Grid.ofRows
private theorem box27919_3_gram51_right_eq : splitChild? row27919Orientation.signs box27919_3_gram51_run0 0 0 1 7 (-75714940659644) true = box27919_3_gram51_right := by decide +kernel

private def box27919_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram51_left.bind (run row27919Orientation.signs 4 0x5341547143717031))).map Grid.toRows)
private def box27919_3_gram52_run0 : Option (Grid 12) := box27919_3_gram52_run0Rows.map Grid.ofRows
private theorem box27919_3_gram52_run0_eq : (box27919_3_gram51_left.bind (run row27919Orientation.signs 4 0x5341547143717031)) = box27919_3_gram52_run0 := by decide +kernel

private theorem box27919_3_gram52_run : box27919_3_gram51_left.bind (run row27919Orientation.signs 4 0x5341547143717031) = box27919_3_gram52_run0 :=
  box27919_3_gram52_run0_eq

private def box27919_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram52_run0 0 0 3 7 (52160270458442) false).map Grid.toRows)
private def box27919_3_gram52_left : Option (Grid 12) := box27919_3_gram52_leftRows.map Grid.ofRows
private theorem box27919_3_gram52_left_eq : splitChild? row27919Orientation.signs box27919_3_gram52_run0 0 0 3 7 (52160270458442) false = box27919_3_gram52_left := by decide +kernel

private def box27919_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram52_run0 0 0 3 7 (52160270458442) true).map Grid.toRows)
private def box27919_3_gram52_right : Option (Grid 12) := box27919_3_gram52_rightRows.map Grid.ofRows
private theorem box27919_3_gram52_right_eq : splitChild? row27919Orientation.signs box27919_3_gram52_run0 0 0 3 7 (52160270458442) true = box27919_3_gram52_right := by decide +kernel

private def box27919_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram52_left.bind (run row27919Orientation.signs 12 0x732032a5a395a5745273a7913270a1949173975394534371))).map Grid.toRows)
private def box27919_3_gram53_run0 : Option (Grid 12) := box27919_3_gram53_run0Rows.map Grid.ofRows
private theorem box27919_3_gram53_run0_eq : (box27919_3_gram52_left.bind (run row27919Orientation.signs 12 0x732032a5a395a5745273a7913270a1949173975394534371)) = box27919_3_gram53_run0 := by decide +kernel

private theorem box27919_3_gram53_run : box27919_3_gram52_left.bind (run row27919Orientation.signs 12 0x732032a5a395a5745273a7913270a1949173975394534371) = box27919_3_gram53_run0 :=
  box27919_3_gram53_run0_eq

def box27919_3_gram53 : Tree 12 := .close 12 0x732032a5a395a5745273a7913270a1949173975394534371
private theorem box27919_3_gram53_checked : box27919_3_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram53_run (by decide +kernel)

private def box27919_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram52_right.bind (run row27919Orientation.signs 27 0x21a552a4a574a274a174a754a593a352a7914270a574a17452739753a7915341423140313270a1949173217397539453437170313270))).map Grid.toRows)
private def box27919_3_gram54_run0 : Option (Grid 12) := box27919_3_gram54_run0Rows.map Grid.ofRows
private theorem box27919_3_gram54_run0_eq : (box27919_3_gram52_right.bind (run row27919Orientation.signs 27 0x21a552a4a574a274a174a754a593a352a7914270a574a17452739753a7915341423140313270a1949173217397539453437170313270)) = box27919_3_gram54_run0 := by decide +kernel

private theorem box27919_3_gram54_run : box27919_3_gram52_right.bind (run row27919Orientation.signs 27 0x21a552a4a574a274a174a754a593a352a7914270a574a17452739753a7915341423140313270a1949173217397539453437170313270) = box27919_3_gram54_run0 :=
  box27919_3_gram54_run0_eq

def box27919_3_gram54 : Tree 12 := .close 27 0x21a552a4a574a274a174a754a593a352a7914270a574a17452739753a7915341423140313270a1949173217397539453437170313270
private theorem box27919_3_gram54_checked : box27919_3_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram52_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram54_run (by decide +kernel)

def box27919_3_gram52 : Tree 12 := .split 4 0x5341547143717031 3 7 (52160270458442) box27919_3_gram53 box27919_3_gram54
private theorem box27919_3_gram52_checked : box27919_3_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram51_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram52_run box27919_3_gram52_left_eq box27919_3_gram52_right_eq box27919_3_gram53_checked box27919_3_gram54_checked

private def box27919_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram51_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_3_gram55_run0 : Option (Grid 12) := box27919_3_gram55_run0Rows.map Grid.ofRows
private theorem box27919_3_gram55_run0_eq : (box27919_3_gram51_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_3_gram55_run0 := by decide +kernel

private theorem box27919_3_gram55_run : box27919_3_gram51_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_3_gram55_run0 :=
  box27919_3_gram55_run0_eq

private def box27919_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram55_run0 0 0 3 7 (52160270458442) false).map Grid.toRows)
private def box27919_3_gram55_left : Option (Grid 12) := box27919_3_gram55_leftRows.map Grid.ofRows
private theorem box27919_3_gram55_left_eq : splitChild? row27919Orientation.signs box27919_3_gram55_run0 0 0 3 7 (52160270458442) false = box27919_3_gram55_left := by decide +kernel

private def box27919_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram55_run0 0 0 3 7 (52160270458442) true).map Grid.toRows)
private def box27919_3_gram55_right : Option (Grid 12) := box27919_3_gram55_rightRows.map Grid.ofRows
private theorem box27919_3_gram55_right_eq : splitChild? row27919Orientation.signs box27919_3_gram55_run0 0 0 3 7 (52160270458442) true = box27919_3_gram55_right := by decide +kernel

private def box27919_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram55_left.bind (run row27919Orientation.signs 19 0xa5323271213032a5a395a574a791a19494505273905350414031327091739753437150717031))).map Grid.toRows)
private def box27919_3_gram56_run0 : Option (Grid 12) := box27919_3_gram56_run0Rows.map Grid.ofRows
private theorem box27919_3_gram56_run0_eq : (box27919_3_gram55_left.bind (run row27919Orientation.signs 19 0xa5323271213032a5a395a574a791a19494505273905350414031327091739753437150717031)) = box27919_3_gram56_run0 := by decide +kernel

private theorem box27919_3_gram56_run : box27919_3_gram55_left.bind (run row27919Orientation.signs 19 0xa5323271213032a5a395a574a791a19494505273905350414031327091739753437150717031) = box27919_3_gram56_run0 :=
  box27919_3_gram56_run0_eq

def box27919_3_gram56 : Tree 12 := .close 19 0xa5323271213032a5a395a574a791a19494505273905350414031327091739753437150717031
private theorem box27919_3_gram56_checked : box27919_3_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram56_run (by decide +kernel)

private def box27919_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram55_right.bind (run row27919Orientation.signs 3 0x975353414371))).map Grid.toRows)
private def box27919_3_gram57_run0 : Option (Grid 12) := box27919_3_gram57_run0Rows.map Grid.ofRows
private theorem box27919_3_gram57_run0_eq : (box27919_3_gram55_right.bind (run row27919Orientation.signs 3 0x975353414371)) = box27919_3_gram57_run0 := by decide +kernel

private theorem box27919_3_gram57_run : box27919_3_gram55_right.bind (run row27919Orientation.signs 3 0x975353414371) = box27919_3_gram57_run0 :=
  box27919_3_gram57_run0_eq

private def box27919_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram57_run0 0 0 1 7 (-69826273109344) false).map Grid.toRows)
private def box27919_3_gram57_left : Option (Grid 12) := box27919_3_gram57_leftRows.map Grid.ofRows
private theorem box27919_3_gram57_left_eq : splitChild? row27919Orientation.signs box27919_3_gram57_run0 0 0 1 7 (-69826273109344) false = box27919_3_gram57_left := by decide +kernel

private def box27919_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram57_run0 0 0 1 7 (-69826273109344) true).map Grid.toRows)
private def box27919_3_gram57_right : Option (Grid 12) := box27919_3_gram57_rightRows.map Grid.ofRows
private theorem box27919_3_gram57_right_eq : splitChild? row27919Orientation.signs box27919_3_gram57_run0 0 0 1 7 (-69826273109344) true = box27919_3_gram57_right := by decide +kernel

private def box27919_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram57_left.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739453547143717031))).map Grid.toRows)
private def box27919_3_gram58_run0 : Option (Grid 12) := box27919_3_gram58_run0Rows.map Grid.ofRows
private theorem box27919_3_gram58_run0_eq : (box27919_3_gram57_left.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739453547143717031)) = box27919_3_gram58_run0 := by decide +kernel

private theorem box27919_3_gram58_run : box27919_3_gram57_left.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739453547143717031) = box27919_3_gram58_run0 :=
  box27919_3_gram58_run0_eq

def box27919_3_gram58 : Tree 12 := .close 12 0x32a5a395a5745273a7913270a19491739453547143717031
private theorem box27919_3_gram58_checked : box27919_3_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram57_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram58_run (by decide +kernel)

private def box27919_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram57_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739453547143717031))).map Grid.toRows)
private def box27919_3_gram59_run0 : Option (Grid 12) := box27919_3_gram59_run0Rows.map Grid.ofRows
private theorem box27919_3_gram59_run0_eq : (box27919_3_gram57_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739453547143717031)) = box27919_3_gram59_run0 := by decide +kernel

private theorem box27919_3_gram59_run : box27919_3_gram57_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739453547143717031) = box27919_3_gram59_run0 :=
  box27919_3_gram59_run0_eq

def box27919_3_gram59 : Tree 12 := .close 13 0x32a5a395a5745273a79153413270a19491739453547143717031
private theorem box27919_3_gram59_checked : box27919_3_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram57_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram59_run (by decide +kernel)

def box27919_3_gram57 : Tree 12 := .split 3 0x975353414371 1 7 (-69826273109344) box27919_3_gram58 box27919_3_gram59
private theorem box27919_3_gram57_checked : box27919_3_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram55_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram57_run box27919_3_gram57_left_eq box27919_3_gram57_right_eq box27919_3_gram58_checked box27919_3_gram59_checked

def box27919_3_gram55 : Tree 12 := .split 3 0x534154714371 3 7 (52160270458442) box27919_3_gram56 box27919_3_gram57
private theorem box27919_3_gram55_checked : box27919_3_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram51_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram55_run box27919_3_gram55_left_eq box27919_3_gram55_right_eq box27919_3_gram56_checked box27919_3_gram57_checked

def box27919_3_gram51 : Tree 12 := .split 2 0x94759753 1 7 (-75714940659644) box27919_3_gram52 box27919_3_gram55
private theorem box27919_3_gram51_checked : box27919_3_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram43_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram51_run box27919_3_gram51_left_eq box27919_3_gram51_right_eq box27919_3_gram52_checked box27919_3_gram55_checked

def box27919_3_gram43 : Tree 12 := .split 2 0x43755471 3 7 (40382935357842) box27919_3_gram44 box27919_3_gram51
private theorem box27919_3_gram43_checked : box27919_3_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram27_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram43_run box27919_3_gram43_left_eq box27919_3_gram43_right_eq box27919_3_gram44_checked box27919_3_gram51_checked

def box27919_3_gram27 : Tree 12 := .split 1 0x9783 1 7 (-87492275760244) box27919_3_gram28 box27919_3_gram43
theorem box27919_3_gram27_checked : box27919_3_gram27.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram27_run box27919_3_gram27_left_eq box27919_3_gram27_right_eq box27919_3_gram28_checked box27919_3_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
