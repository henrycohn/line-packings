module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.Bounds

/-! # Gram checks for row 27919 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram28_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_2_gram29_run0 : Option (Grid 12) := box27919_2_gram29_run0Rows.map Grid.ofRows
private theorem box27919_2_gram29_run0_eq : (box27919_2_gram28_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_2_gram29_run0 := by decide +kernel

private theorem box27919_2_gram29_run : box27919_2_gram28_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_2_gram29_run0 :=
  box27919_2_gram29_run0_eq

private def box27919_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram29_run0 0 0 1 7 (-86682027774671) false).map Grid.toRows)
private def box27919_2_gram29_left : Option (Grid 12) := box27919_2_gram29_leftRows.map Grid.ofRows
private theorem box27919_2_gram29_left_eq : splitChild? row27919Orientation.signs box27919_2_gram29_run0 0 0 1 7 (-86682027774671) false = box27919_2_gram29_left := by decide +kernel

private def box27919_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram29_run0 0 0 1 7 (-86682027774671) true).map Grid.toRows)
private def box27919_2_gram29_right : Option (Grid 12) := box27919_2_gram29_rightRows.map Grid.ofRows
private theorem box27919_2_gram29_right_eq : splitChild? row27919Orientation.signs box27919_2_gram29_run0 0 0 1 7 (-86682027774671) true = box27919_2_gram29_right := by decide +kernel

private def box27919_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram29_left.bind (run row27919Orientation.signs 3 0x945043755471))).map Grid.toRows)
private def box27919_2_gram30_run0 : Option (Grid 12) := box27919_2_gram30_run0Rows.map Grid.ofRows
private theorem box27919_2_gram30_run0_eq : (box27919_2_gram29_left.bind (run row27919Orientation.signs 3 0x945043755471)) = box27919_2_gram30_run0 := by decide +kernel

private theorem box27919_2_gram30_run : box27919_2_gram29_left.bind (run row27919Orientation.signs 3 0x945043755471) = box27919_2_gram30_run0 :=
  box27919_2_gram30_run0_eq

private def box27919_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram30_run0 0 0 3 7 (39396362540814) false).map Grid.toRows)
private def box27919_2_gram30_left : Option (Grid 12) := box27919_2_gram30_leftRows.map Grid.ofRows
private theorem box27919_2_gram30_left_eq : splitChild? row27919Orientation.signs box27919_2_gram30_run0 0 0 3 7 (39396362540814) false = box27919_2_gram30_left := by decide +kernel

private def box27919_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram30_run0 0 0 3 7 (39396362540814) true).map Grid.toRows)
private def box27919_2_gram30_right : Option (Grid 12) := box27919_2_gram30_rightRows.map Grid.ofRows
private theorem box27919_2_gram30_right_eq : splitChild? row27919Orientation.signs box27919_2_gram30_run0 0 0 3 7 (39396362540814) true = box27919_2_gram30_right := by decide +kernel

private theorem box27919_2_gram31_run : box27919_2_gram30_left.bind (run row27919Orientation.signs 0 0x0) = box27919_2_gram30_left :=
  run_from_zero row27919Orientation.signs 0 box27919_2_gram30_left

private def box27919_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram30_left 0 0 1 7 (-98503444083135) false).map Grid.toRows)
private def box27919_2_gram31_left : Option (Grid 12) := box27919_2_gram31_leftRows.map Grid.ofRows
private theorem box27919_2_gram31_left_eq : splitChild? row27919Orientation.signs box27919_2_gram30_left 0 0 1 7 (-98503444083135) false = box27919_2_gram31_left := by decide +kernel

private def box27919_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram30_left 0 0 1 7 (-98503444083135) true).map Grid.toRows)
private def box27919_2_gram31_right : Option (Grid 12) := box27919_2_gram31_rightRows.map Grid.ofRows
private theorem box27919_2_gram31_right_eq : splitChild? row27919Orientation.signs box27919_2_gram30_left 0 0 1 7 (-98503444083135) true = box27919_2_gram31_right := by decide +kernel

private def box27919_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram31_left.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_2_gram32_run0 : Option (Grid 12) := box27919_2_gram32_run0Rows.map Grid.ofRows
private theorem box27919_2_gram32_run0_eq : (box27919_2_gram31_left.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_2_gram32_run0 := by decide +kernel

private theorem box27919_2_gram32_run : box27919_2_gram31_left.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_2_gram32_run0 :=
  box27919_2_gram32_run0_eq

private def box27919_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram32_run0 0 0 3 7 (27574946232350) false).map Grid.toRows)
private def box27919_2_gram32_left : Option (Grid 12) := box27919_2_gram32_leftRows.map Grid.ofRows
private theorem box27919_2_gram32_left_eq : splitChild? row27919Orientation.signs box27919_2_gram32_run0 0 0 3 7 (27574946232350) false = box27919_2_gram32_left := by decide +kernel

private def box27919_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram32_run0 0 0 3 7 (27574946232350) true).map Grid.toRows)
private def box27919_2_gram32_right : Option (Grid 12) := box27919_2_gram32_rightRows.map Grid.ofRows
private theorem box27919_2_gram32_right_eq : splitChild? row27919Orientation.signs box27919_2_gram32_run0 0 0 3 7 (27574946232350) true = box27919_2_gram32_right := by decide +kernel

private def box27919_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram32_left.bind (run row27919Orientation.signs 10 0x32a5a395a574a7913270a1949173975394537031))).map Grid.toRows)
private def box27919_2_gram33_run0 : Option (Grid 12) := box27919_2_gram33_run0Rows.map Grid.ofRows
private theorem box27919_2_gram33_run0_eq : (box27919_2_gram32_left.bind (run row27919Orientation.signs 10 0x32a5a395a574a7913270a1949173975394537031)) = box27919_2_gram33_run0 := by decide +kernel

private theorem box27919_2_gram33_run : box27919_2_gram32_left.bind (run row27919Orientation.signs 10 0x32a5a395a574a7913270a1949173975394537031) = box27919_2_gram33_run0 :=
  box27919_2_gram33_run0_eq

def box27919_2_gram33 : Tree 12 := .close 10 0x32a5a395a574a7913270a1949173975394537031
private theorem box27919_2_gram33_checked : box27919_2_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram33_run (by decide +kernel)

private def box27919_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram32_right.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975394537031))).map Grid.toRows)
private def box27919_2_gram34_run0 : Option (Grid 12) := box27919_2_gram34_run0Rows.map Grid.ofRows
private theorem box27919_2_gram34_run0_eq : (box27919_2_gram32_right.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975394537031)) = box27919_2_gram34_run0 := by decide +kernel

private theorem box27919_2_gram34_run : box27919_2_gram32_right.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975394537031) = box27919_2_gram34_run0 :=
  box27919_2_gram34_run0_eq

def box27919_2_gram34 : Tree 12 := .close 11 0x32a5a395a5745273a7913270a1949173975394537031
private theorem box27919_2_gram34_checked : box27919_2_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram34_run (by decide +kernel)

def box27919_2_gram32 : Tree 12 := .split 3 0x534154714371 3 7 (27574946232350) box27919_2_gram33 box27919_2_gram34
private theorem box27919_2_gram32_checked : box27919_2_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram32_run box27919_2_gram32_left_eq box27919_2_gram32_right_eq box27919_2_gram33_checked box27919_2_gram34_checked

private def box27919_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram31_right.bind (run row27919Orientation.signs 4 0x9453534154714371))).map Grid.toRows)
private def box27919_2_gram35_run0 : Option (Grid 12) := box27919_2_gram35_run0Rows.map Grid.ofRows
private theorem box27919_2_gram35_run0_eq : (box27919_2_gram31_right.bind (run row27919Orientation.signs 4 0x9453534154714371)) = box27919_2_gram35_run0 := by decide +kernel

private theorem box27919_2_gram35_run : box27919_2_gram31_right.bind (run row27919Orientation.signs 4 0x9453534154714371) = box27919_2_gram35_run0 :=
  box27919_2_gram35_run0_eq

private def box27919_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram35_run0 0 0 3 7 (27574946232350) false).map Grid.toRows)
private def box27919_2_gram35_left : Option (Grid 12) := box27919_2_gram35_leftRows.map Grid.ofRows
private theorem box27919_2_gram35_left_eq : splitChild? row27919Orientation.signs box27919_2_gram35_run0 0 0 3 7 (27574946232350) false = box27919_2_gram35_left := by decide +kernel

private def box27919_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram35_run0 0 0 3 7 (27574946232350) true).map Grid.toRows)
private def box27919_2_gram35_right : Option (Grid 12) := box27919_2_gram35_rightRows.map Grid.ofRows
private theorem box27919_2_gram35_right_eq : splitChild? row27919Orientation.signs box27919_2_gram35_run0 0 0 3 7 (27574946232350) true = box27919_2_gram35_right := by decide +kernel

private def box27919_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram35_left.bind (run row27919Orientation.signs 9 0x32a5a395a574a7913270a194917397537031))).map Grid.toRows)
private def box27919_2_gram36_run0 : Option (Grid 12) := box27919_2_gram36_run0Rows.map Grid.ofRows
private theorem box27919_2_gram36_run0_eq : (box27919_2_gram35_left.bind (run row27919Orientation.signs 9 0x32a5a395a574a7913270a194917397537031)) = box27919_2_gram36_run0 := by decide +kernel

private theorem box27919_2_gram36_run : box27919_2_gram35_left.bind (run row27919Orientation.signs 9 0x32a5a395a574a7913270a194917397537031) = box27919_2_gram36_run0 :=
  box27919_2_gram36_run0_eq

def box27919_2_gram36 : Tree 12 := .close 9 0x32a5a395a574a7913270a194917397537031
private theorem box27919_2_gram36_checked : box27919_2_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram36_run (by decide +kernel)

private def box27919_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram35_right.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913270a194917397537031))).map Grid.toRows)
private def box27919_2_gram37_run0 : Option (Grid 12) := box27919_2_gram37_run0Rows.map Grid.ofRows
private theorem box27919_2_gram37_run0_eq : (box27919_2_gram35_right.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913270a194917397537031)) = box27919_2_gram37_run0 := by decide +kernel

private theorem box27919_2_gram37_run : box27919_2_gram35_right.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913270a194917397537031) = box27919_2_gram37_run0 :=
  box27919_2_gram37_run0_eq

def box27919_2_gram37 : Tree 12 := .close 10 0x32a5a395a5745273a7913270a194917397537031
private theorem box27919_2_gram37_checked : box27919_2_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram37_run (by decide +kernel)

def box27919_2_gram35 : Tree 12 := .split 4 0x9453534154714371 3 7 (27574946232350) box27919_2_gram36 box27919_2_gram37
private theorem box27919_2_gram35_checked : box27919_2_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram31_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram35_run box27919_2_gram35_left_eq box27919_2_gram35_right_eq box27919_2_gram36_checked box27919_2_gram37_checked

def box27919_2_gram31 : Tree 12 := .split 0 0x0 1 7 (-98503444083135) box27919_2_gram32 box27919_2_gram35
private theorem box27919_2_gram31_checked : box27919_2_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram31_run box27919_2_gram31_left_eq box27919_2_gram31_right_eq box27919_2_gram32_checked box27919_2_gram35_checked

private theorem box27919_2_gram38_run : box27919_2_gram30_right.bind (run row27919Orientation.signs 0 0x0) = box27919_2_gram30_right :=
  run_from_zero row27919Orientation.signs 0 box27919_2_gram30_right

private def box27919_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram30_right 0 0 1 7 (-98503444083135) false).map Grid.toRows)
private def box27919_2_gram38_left : Option (Grid 12) := box27919_2_gram38_leftRows.map Grid.ofRows
private theorem box27919_2_gram38_left_eq : splitChild? row27919Orientation.signs box27919_2_gram30_right 0 0 1 7 (-98503444083135) false = box27919_2_gram38_left := by decide +kernel

private def box27919_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram30_right 0 0 1 7 (-98503444083135) true).map Grid.toRows)
private def box27919_2_gram38_right : Option (Grid 12) := box27919_2_gram38_rightRows.map Grid.ofRows
private theorem box27919_2_gram38_right_eq : splitChild? row27919Orientation.signs box27919_2_gram30_right 0 0 1 7 (-98503444083135) true = box27919_2_gram38_right := by decide +kernel

private def box27919_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram38_left.bind (run row27919Orientation.signs 20 0xa253a543a031a395a574a174a79152739173975353414375a1949453915353413270547143717031))).map Grid.toRows)
private def box27919_2_gram39_run0 : Option (Grid 12) := box27919_2_gram39_run0Rows.map Grid.ofRows
private theorem box27919_2_gram39_run0_eq : (box27919_2_gram38_left.bind (run row27919Orientation.signs 20 0xa253a543a031a395a574a174a79152739173975353414375a1949453915353413270547143717031)) = box27919_2_gram39_run0 := by decide +kernel

private theorem box27919_2_gram39_run : box27919_2_gram38_left.bind (run row27919Orientation.signs 20 0xa253a543a031a395a574a174a79152739173975353414375a1949453915353413270547143717031) = box27919_2_gram39_run0 :=
  box27919_2_gram39_run0_eq

private def box27919_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram39_run0 0 0 3 7 (51217778849278) false).map Grid.toRows)
private def box27919_2_gram39_left : Option (Grid 12) := box27919_2_gram39_leftRows.map Grid.ofRows
private theorem box27919_2_gram39_left_eq : splitChild? row27919Orientation.signs box27919_2_gram39_run0 0 0 3 7 (51217778849278) false = box27919_2_gram39_left := by decide +kernel

private def box27919_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram39_run0 0 0 3 7 (51217778849278) true).map Grid.toRows)
private def box27919_2_gram39_right : Option (Grid 12) := box27919_2_gram39_rightRows.map Grid.ofRows
private theorem box27919_2_gram39_right_eq : splitChild? row27919Orientation.signs box27919_2_gram39_run0 0 0 3 7 (51217778849278) true = box27919_2_gram39_right := by decide +kernel

private def box27919_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram39_left.bind (run row27919Orientation.signs 16 0xa532a5903270a395a095a5745273907350739753a543a0724371a73170313270))).map Grid.toRows)
private def box27919_2_gram40_run0 : Option (Grid 12) := box27919_2_gram40_run0Rows.map Grid.ofRows
private theorem box27919_2_gram40_run0_eq : (box27919_2_gram39_left.bind (run row27919Orientation.signs 16 0xa532a5903270a395a095a5745273907350739753a543a0724371a73170313270)) = box27919_2_gram40_run0 := by decide +kernel

private theorem box27919_2_gram40_run : box27919_2_gram39_left.bind (run row27919Orientation.signs 16 0xa532a5903270a395a095a5745273907350739753a543a0724371a73170313270) = box27919_2_gram40_run0 :=
  box27919_2_gram40_run0_eq

def box27919_2_gram40 : Tree 12 := .close 16 0xa532a5903270a395a095a5745273907350739753a543a0724371a73170313270
private theorem box27919_2_gram40_checked : box27919_2_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram40_run (by decide +kernel)

private def box27919_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram39_right.bind (run row27919Orientation.signs 15 0xa593a372a752a532a731327032a5a3955273a253a5434371327170313270))).map Grid.toRows)
private def box27919_2_gram41_run0 : Option (Grid 12) := box27919_2_gram41_run0Rows.map Grid.ofRows
private theorem box27919_2_gram41_run0_eq : (box27919_2_gram39_right.bind (run row27919Orientation.signs 15 0xa593a372a752a532a731327032a5a3955273a253a5434371327170313270)) = box27919_2_gram41_run0 := by decide +kernel

private theorem box27919_2_gram41_run : box27919_2_gram39_right.bind (run row27919Orientation.signs 15 0xa593a372a752a532a731327032a5a3955273a253a5434371327170313270) = box27919_2_gram41_run0 :=
  box27919_2_gram41_run0_eq

def box27919_2_gram41 : Tree 12 := .close 15 0xa593a372a752a532a731327032a5a3955273a253a5434371327170313270
private theorem box27919_2_gram41_checked : box27919_2_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram41_run (by decide +kernel)

def box27919_2_gram39 : Tree 12 := .split 20 0xa253a543a031a395a574a174a79152739173975353414375a1949453915353413270547143717031 3 7 (51217778849278) box27919_2_gram40 box27919_2_gram41
private theorem box27919_2_gram39_checked : box27919_2_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram39_run box27919_2_gram39_left_eq box27919_2_gram39_right_eq box27919_2_gram40_checked box27919_2_gram41_checked

private def box27919_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram38_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_2_gram42_run0 : Option (Grid 12) := box27919_2_gram42_run0Rows.map Grid.ofRows
private theorem box27919_2_gram42_run0_eq : (box27919_2_gram38_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_2_gram42_run0 := by decide +kernel

private theorem box27919_2_gram42_run : box27919_2_gram38_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_2_gram42_run0 :=
  box27919_2_gram42_run0_eq

private def box27919_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram42_run0 0 0 3 7 (51217778849278) false).map Grid.toRows)
private def box27919_2_gram42_left : Option (Grid 12) := box27919_2_gram42_leftRows.map Grid.ofRows
private theorem box27919_2_gram42_left_eq : splitChild? row27919Orientation.signs box27919_2_gram42_run0 0 0 3 7 (51217778849278) false = box27919_2_gram42_left := by decide +kernel

private def box27919_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram42_run0 0 0 3 7 (51217778849278) true).map Grid.toRows)
private def box27919_2_gram42_right : Option (Grid 12) := box27919_2_gram42_rightRows.map Grid.ofRows
private theorem box27919_2_gram42_right_eq : splitChild? row27919Orientation.signs box27919_2_gram42_run0 0 0 3 7 (51217778849278) true = box27919_2_gram42_right := by decide +kernel

private def box27919_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram42_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975394537031))).map Grid.toRows)
private def box27919_2_gram43_run0 : Option (Grid 12) := box27919_2_gram43_run0Rows.map Grid.ofRows
private theorem box27919_2_gram43_run0_eq : (box27919_2_gram42_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975394537031)) = box27919_2_gram43_run0 := by decide +kernel

private theorem box27919_2_gram43_run : box27919_2_gram42_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975394537031) = box27919_2_gram43_run0 :=
  box27919_2_gram43_run0_eq

def box27919_2_gram43 : Tree 12 := .close 11 0x32a5a395a5745273a7913270a1949173975394537031
private theorem box27919_2_gram43_checked : box27919_2_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram43_run (by decide +kernel)

private def box27919_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram42_right.bind (run row27919Orientation.signs 12 0x732032a5a395a5745273a7913270a1949173975394537031))).map Grid.toRows)
private def box27919_2_gram44_run0 : Option (Grid 12) := box27919_2_gram44_run0Rows.map Grid.ofRows
private theorem box27919_2_gram44_run0_eq : (box27919_2_gram42_right.bind (run row27919Orientation.signs 12 0x732032a5a395a5745273a7913270a1949173975394537031)) = box27919_2_gram44_run0 := by decide +kernel

private theorem box27919_2_gram44_run : box27919_2_gram42_right.bind (run row27919Orientation.signs 12 0x732032a5a395a5745273a7913270a1949173975394537031) = box27919_2_gram44_run0 :=
  box27919_2_gram44_run0_eq

def box27919_2_gram44 : Tree 12 := .close 12 0x732032a5a395a5745273a7913270a1949173975394537031
private theorem box27919_2_gram44_checked : box27919_2_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram44_run (by decide +kernel)

def box27919_2_gram42 : Tree 12 := .split 3 0x534154714371 3 7 (51217778849278) box27919_2_gram43 box27919_2_gram44
private theorem box27919_2_gram42_checked : box27919_2_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram42_run box27919_2_gram42_left_eq box27919_2_gram42_right_eq box27919_2_gram43_checked box27919_2_gram44_checked

def box27919_2_gram38 : Tree 12 := .split 0 0x0 1 7 (-98503444083135) box27919_2_gram39 box27919_2_gram42
private theorem box27919_2_gram38_checked : box27919_2_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram38_run box27919_2_gram38_left_eq box27919_2_gram38_right_eq box27919_2_gram39_checked box27919_2_gram42_checked

def box27919_2_gram30 : Tree 12 := .split 3 0x945043755471 3 7 (39396362540814) box27919_2_gram31 box27919_2_gram38
private theorem box27919_2_gram30_checked : box27919_2_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram29_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram30_run box27919_2_gram30_left_eq box27919_2_gram30_right_eq box27919_2_gram31_checked box27919_2_gram38_checked

private def box27919_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram29_right.bind (run row27919Orientation.signs 3 0x854143755471))).map Grid.toRows)
private def box27919_2_gram45_run0 : Option (Grid 12) := box27919_2_gram45_run0Rows.map Grid.ofRows
private theorem box27919_2_gram45_run0_eq : (box27919_2_gram29_right.bind (run row27919Orientation.signs 3 0x854143755471)) = box27919_2_gram45_run0 := by decide +kernel

private theorem box27919_2_gram45_run : box27919_2_gram29_right.bind (run row27919Orientation.signs 3 0x854143755471) = box27919_2_gram45_run0 :=
  box27919_2_gram45_run0_eq

private def box27919_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram45_run0 0 0 3 7 (39396362540814) false).map Grid.toRows)
private def box27919_2_gram45_left : Option (Grid 12) := box27919_2_gram45_leftRows.map Grid.ofRows
private theorem box27919_2_gram45_left_eq : splitChild? row27919Orientation.signs box27919_2_gram45_run0 0 0 3 7 (39396362540814) false = box27919_2_gram45_left := by decide +kernel

private def box27919_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram45_run0 0 0 3 7 (39396362540814) true).map Grid.toRows)
private def box27919_2_gram45_right : Option (Grid 12) := box27919_2_gram45_rightRows.map Grid.ofRows
private theorem box27919_2_gram45_right_eq : splitChild? row27919Orientation.signs box27919_2_gram45_run0 0 0 3 7 (39396362540814) true = box27919_2_gram45_right := by decide +kernel

private theorem box27919_2_gram46_run : box27919_2_gram45_left.bind (run row27919Orientation.signs 0 0x0) = box27919_2_gram45_left :=
  run_from_zero row27919Orientation.signs 0 box27919_2_gram45_left

private def box27919_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram45_left 0 0 1 7 (-74860611466207) false).map Grid.toRows)
private def box27919_2_gram46_left : Option (Grid 12) := box27919_2_gram46_leftRows.map Grid.ofRows
private theorem box27919_2_gram46_left_eq : splitChild? row27919Orientation.signs box27919_2_gram45_left 0 0 1 7 (-74860611466207) false = box27919_2_gram46_left := by decide +kernel

private def box27919_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram45_left 0 0 1 7 (-74860611466207) true).map Grid.toRows)
private def box27919_2_gram46_right : Option (Grid 12) := box27919_2_gram46_rightRows.map Grid.ofRows
private theorem box27919_2_gram46_right_eq : splitChild? row27919Orientation.signs box27919_2_gram45_left 0 0 1 7 (-74860611466207) true = box27919_2_gram46_right := by decide +kernel

private def box27919_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram46_left.bind (run row27919Orientation.signs 5 0x94505041403154714371))).map Grid.toRows)
private def box27919_2_gram47_run0 : Option (Grid 12) := box27919_2_gram47_run0Rows.map Grid.ofRows
private theorem box27919_2_gram47_run0_eq : (box27919_2_gram46_left.bind (run row27919Orientation.signs 5 0x94505041403154714371)) = box27919_2_gram47_run0 := by decide +kernel

private theorem box27919_2_gram47_run : box27919_2_gram46_left.bind (run row27919Orientation.signs 5 0x94505041403154714371) = box27919_2_gram47_run0 :=
  box27919_2_gram47_run0_eq

private def box27919_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram47_run0 0 0 3 7 (27574946232350) false).map Grid.toRows)
private def box27919_2_gram47_left : Option (Grid 12) := box27919_2_gram47_leftRows.map Grid.ofRows
private theorem box27919_2_gram47_left_eq : splitChild? row27919Orientation.signs box27919_2_gram47_run0 0 0 3 7 (27574946232350) false = box27919_2_gram47_left := by decide +kernel

private def box27919_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram47_run0 0 0 3 7 (27574946232350) true).map Grid.toRows)
private def box27919_2_gram47_right : Option (Grid 12) := box27919_2_gram47_rightRows.map Grid.ofRows
private theorem box27919_2_gram47_right_eq : splitChild? row27919Orientation.signs box27919_2_gram47_run0 0 0 3 7 (27574946232350) true = box27919_2_gram47_right := by decide +kernel

private def box27919_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram47_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975353717031))).map Grid.toRows)
private def box27919_2_gram48_run0 : Option (Grid 12) := box27919_2_gram48_run0Rows.map Grid.ofRows
private theorem box27919_2_gram48_run0_eq : (box27919_2_gram47_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975353717031)) = box27919_2_gram48_run0 := by decide +kernel

private theorem box27919_2_gram48_run : box27919_2_gram47_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975353717031) = box27919_2_gram48_run0 :=
  box27919_2_gram48_run0_eq

def box27919_2_gram48 : Tree 12 := .close 11 0x32a5a395a5745273a7913270a1949173975353717031
private theorem box27919_2_gram48_checked : box27919_2_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram48_run (by decide +kernel)

private def box27919_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram47_right.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975353717031))).map Grid.toRows)
private def box27919_2_gram49_run0 : Option (Grid 12) := box27919_2_gram49_run0Rows.map Grid.ofRows
private theorem box27919_2_gram49_run0_eq : (box27919_2_gram47_right.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975353717031)) = box27919_2_gram49_run0 := by decide +kernel

private theorem box27919_2_gram49_run : box27919_2_gram47_right.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913270a1949173975353717031) = box27919_2_gram49_run0 :=
  box27919_2_gram49_run0_eq

def box27919_2_gram49 : Tree 12 := .close 11 0x32a5a395a5745273a7913270a1949173975353717031
private theorem box27919_2_gram49_checked : box27919_2_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram47_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram49_run (by decide +kernel)

def box27919_2_gram47 : Tree 12 := .split 5 0x94505041403154714371 3 7 (27574946232350) box27919_2_gram48 box27919_2_gram49
private theorem box27919_2_gram47_checked : box27919_2_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram46_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram47_run box27919_2_gram47_left_eq box27919_2_gram47_right_eq box27919_2_gram48_checked box27919_2_gram49_checked

private def box27919_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram46_right.bind (run row27919Orientation.signs 8 0x94505341504140313270547143717031))).map Grid.toRows)
private def box27919_2_gram50_run0 : Option (Grid 12) := box27919_2_gram50_run0Rows.map Grid.ofRows
private theorem box27919_2_gram50_run0_eq : (box27919_2_gram46_right.bind (run row27919Orientation.signs 8 0x94505341504140313270547143717031)) = box27919_2_gram50_run0 := by decide +kernel

private theorem box27919_2_gram50_run : box27919_2_gram46_right.bind (run row27919Orientation.signs 8 0x94505341504140313270547143717031) = box27919_2_gram50_run0 :=
  box27919_2_gram50_run0_eq

private def box27919_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram50_run0 0 0 3 7 (27574946232350) false).map Grid.toRows)
private def box27919_2_gram50_left : Option (Grid 12) := box27919_2_gram50_leftRows.map Grid.ofRows
private theorem box27919_2_gram50_left_eq : splitChild? row27919Orientation.signs box27919_2_gram50_run0 0 0 3 7 (27574946232350) false = box27919_2_gram50_left := by decide +kernel

private def box27919_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram50_run0 0 0 3 7 (27574946232350) true).map Grid.toRows)
private def box27919_2_gram50_right : Option (Grid 12) := box27919_2_gram50_rightRows.map Grid.ofRows
private theorem box27919_2_gram50_right_eq : splitChild? row27919Orientation.signs box27919_2_gram50_run0 0 0 3 7 (27574946232350) true = box27919_2_gram50_right := by decide +kernel

private def box27919_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram50_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913210a1949173217397535371))).map Grid.toRows)
private def box27919_2_gram51_run0 : Option (Grid 12) := box27919_2_gram51_run0Rows.map Grid.ofRows
private theorem box27919_2_gram51_run0_eq : (box27919_2_gram50_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913210a1949173217397535371)) = box27919_2_gram51_run0 := by decide +kernel

private theorem box27919_2_gram51_run : box27919_2_gram50_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913210a1949173217397535371) = box27919_2_gram51_run0 :=
  box27919_2_gram51_run0_eq

def box27919_2_gram51 : Tree 12 := .close 11 0x32a5a395a5745273a7913210a1949173217397535371
private theorem box27919_2_gram51_checked : box27919_2_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram50_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram51_run (by decide +kernel)

private def box27919_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram50_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413250a19452739173975353714371))).map Grid.toRows)
private def box27919_2_gram52_run0 : Option (Grid 12) := box27919_2_gram52_run0Rows.map Grid.ofRows
private theorem box27919_2_gram52_run0_eq : (box27919_2_gram50_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413250a19452739173975353714371)) = box27919_2_gram52_run0 := by decide +kernel

private theorem box27919_2_gram52_run : box27919_2_gram50_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413250a19452739173975353714371) = box27919_2_gram52_run0 :=
  box27919_2_gram52_run0_eq

def box27919_2_gram52 : Tree 12 := .close 13 0x32a5a395a5745273a79153413250a19452739173975353714371
private theorem box27919_2_gram52_checked : box27919_2_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram52_run (by decide +kernel)

def box27919_2_gram50 : Tree 12 := .split 8 0x94505341504140313270547143717031 3 7 (27574946232350) box27919_2_gram51 box27919_2_gram52
private theorem box27919_2_gram50_checked : box27919_2_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram46_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram50_run box27919_2_gram50_left_eq box27919_2_gram50_right_eq box27919_2_gram51_checked box27919_2_gram52_checked

def box27919_2_gram46 : Tree 12 := .split 0 0x0 1 7 (-74860611466207) box27919_2_gram47 box27919_2_gram50
private theorem box27919_2_gram46_checked : box27919_2_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram45_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram46_run box27919_2_gram46_left_eq box27919_2_gram46_right_eq box27919_2_gram47_checked box27919_2_gram50_checked

private def box27919_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram45_right.bind (run row27919Orientation.signs 2 0x94759753))).map Grid.toRows)
private def box27919_2_gram53_run0 : Option (Grid 12) := box27919_2_gram53_run0Rows.map Grid.ofRows
private theorem box27919_2_gram53_run0_eq : (box27919_2_gram45_right.bind (run row27919Orientation.signs 2 0x94759753)) = box27919_2_gram53_run0 := by decide +kernel

private theorem box27919_2_gram53_run : box27919_2_gram45_right.bind (run row27919Orientation.signs 2 0x94759753) = box27919_2_gram53_run0 :=
  box27919_2_gram53_run0_eq

private def box27919_2_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram53_run0 0 0 1 7 (-74860611466207) false).map Grid.toRows)
private def box27919_2_gram53_left : Option (Grid 12) := box27919_2_gram53_leftRows.map Grid.ofRows
private theorem box27919_2_gram53_left_eq : splitChild? row27919Orientation.signs box27919_2_gram53_run0 0 0 1 7 (-74860611466207) false = box27919_2_gram53_left := by decide +kernel

private def box27919_2_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram53_run0 0 0 1 7 (-74860611466207) true).map Grid.toRows)
private def box27919_2_gram53_right : Option (Grid 12) := box27919_2_gram53_rightRows.map Grid.ofRows
private theorem box27919_2_gram53_right_eq : splitChild? row27919Orientation.signs box27919_2_gram53_run0 0 0 1 7 (-74860611466207) true = box27919_2_gram53_right := by decide +kernel

private def box27919_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram53_left.bind (run row27919Orientation.signs 4 0x5341547143717031))).map Grid.toRows)
private def box27919_2_gram54_run0 : Option (Grid 12) := box27919_2_gram54_run0Rows.map Grid.ofRows
private theorem box27919_2_gram54_run0_eq : (box27919_2_gram53_left.bind (run row27919Orientation.signs 4 0x5341547143717031)) = box27919_2_gram54_run0 := by decide +kernel

private theorem box27919_2_gram54_run : box27919_2_gram53_left.bind (run row27919Orientation.signs 4 0x5341547143717031) = box27919_2_gram54_run0 :=
  box27919_2_gram54_run0_eq

private def box27919_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram54_run0 0 0 3 7 (51217778849278) false).map Grid.toRows)
private def box27919_2_gram54_left : Option (Grid 12) := box27919_2_gram54_leftRows.map Grid.ofRows
private theorem box27919_2_gram54_left_eq : splitChild? row27919Orientation.signs box27919_2_gram54_run0 0 0 3 7 (51217778849278) false = box27919_2_gram54_left := by decide +kernel

private def box27919_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram54_run0 0 0 3 7 (51217778849278) true).map Grid.toRows)
private def box27919_2_gram54_right : Option (Grid 12) := box27919_2_gram54_rightRows.map Grid.ofRows
private theorem box27919_2_gram54_right_eq : splitChild? row27919Orientation.signs box27919_2_gram54_run0 0 0 3 7 (51217778849278) true = box27919_2_gram54_right := by decide +kernel

private def box27919_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram54_left.bind (run row27919Orientation.signs 20 0x329792a532a5a395a295a574a2749253a79142313270a19452739173217397539453437170313270))).map Grid.toRows)
private def box27919_2_gram55_run0 : Option (Grid 12) := box27919_2_gram55_run0Rows.map Grid.ofRows
private theorem box27919_2_gram55_run0_eq : (box27919_2_gram54_left.bind (run row27919Orientation.signs 20 0x329792a532a5a395a295a574a2749253a79142313270a19452739173217397539453437170313270)) = box27919_2_gram55_run0 := by decide +kernel

private theorem box27919_2_gram55_run : box27919_2_gram54_left.bind (run row27919Orientation.signs 20 0x329792a532a5a395a295a574a2749253a79142313270a19452739173217397539453437170313270) = box27919_2_gram55_run0 :=
  box27919_2_gram55_run0_eq

def box27919_2_gram55 : Tree 12 := .close 20 0x329792a532a5a395a295a574a2749253a79142313270a19452739173217397539453437170313270
private theorem box27919_2_gram55_checked : box27919_2_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram54_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram55_run (by decide +kernel)

private def box27919_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram54_right.bind (run row27919Orientation.signs 23 0xa742a732a79142713271a2314231a321213032a5a395a574a1745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_2_gram56_run0 : Option (Grid 12) := box27919_2_gram56_run0Rows.map Grid.ofRows
private theorem box27919_2_gram56_run0_eq : (box27919_2_gram54_right.bind (run row27919Orientation.signs 23 0xa742a732a79142713271a2314231a321213032a5a395a574a1745273a79153413270a19491739753945343717031)) = box27919_2_gram56_run0 := by decide +kernel

private theorem box27919_2_gram56_run : box27919_2_gram54_right.bind (run row27919Orientation.signs 23 0xa742a732a79142713271a2314231a321213032a5a395a574a1745273a79153413270a19491739753945343717031) = box27919_2_gram56_run0 :=
  box27919_2_gram56_run0_eq

def box27919_2_gram56 : Tree 12 := .close 23 0xa742a732a79142713271a2314231a321213032a5a395a574a1745273a79153413270a19491739753945343717031
private theorem box27919_2_gram56_checked : box27919_2_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram54_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram56_run (by decide +kernel)

def box27919_2_gram54 : Tree 12 := .split 4 0x5341547143717031 3 7 (51217778849278) box27919_2_gram55 box27919_2_gram56
private theorem box27919_2_gram54_checked : box27919_2_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram53_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram54_run box27919_2_gram54_left_eq box27919_2_gram54_right_eq box27919_2_gram55_checked box27919_2_gram56_checked

private def box27919_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram53_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_2_gram57_run0 : Option (Grid 12) := box27919_2_gram57_run0Rows.map Grid.ofRows
private theorem box27919_2_gram57_run0_eq : (box27919_2_gram53_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_2_gram57_run0 := by decide +kernel

private theorem box27919_2_gram57_run : box27919_2_gram53_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_2_gram57_run0 :=
  box27919_2_gram57_run0_eq

private def box27919_2_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram57_run0 0 0 3 7 (51217778849278) false).map Grid.toRows)
private def box27919_2_gram57_left : Option (Grid 12) := box27919_2_gram57_leftRows.map Grid.ofRows
private theorem box27919_2_gram57_left_eq : splitChild? row27919Orientation.signs box27919_2_gram57_run0 0 0 3 7 (51217778849278) false = box27919_2_gram57_left := by decide +kernel

private def box27919_2_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram57_run0 0 0 3 7 (51217778849278) true).map Grid.toRows)
private def box27919_2_gram57_right : Option (Grid 12) := box27919_2_gram57_rightRows.map Grid.ofRows
private theorem box27919_2_gram57_right_eq : splitChild? row27919Orientation.signs box27919_2_gram57_run0 0 0 3 7 (51217778849278) true = box27919_2_gram57_right := by decide +kernel

private def box27919_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram57_left.bind (run row27919Orientation.signs 27 0x92a692a5a295a574a274a7919650a1946573925363727652423194505273917321739753905353415041403132706072437150717031))).map Grid.toRows)
private def box27919_2_gram58_run0 : Option (Grid 12) := box27919_2_gram58_run0Rows.map Grid.ofRows
private theorem box27919_2_gram58_run0_eq : (box27919_2_gram57_left.bind (run row27919Orientation.signs 27 0x92a692a5a295a574a274a7919650a1946573925363727652423194505273917321739753905353415041403132706072437150717031)) = box27919_2_gram58_run0 := by decide +kernel

private theorem box27919_2_gram58_run : box27919_2_gram57_left.bind (run row27919Orientation.signs 27 0x92a692a5a295a574a274a7919650a1946573925363727652423194505273917321739753905353415041403132706072437150717031) = box27919_2_gram58_run0 :=
  box27919_2_gram58_run0_eq

def box27919_2_gram58 : Tree 12 := .close 27 0x92a692a5a295a574a274a7919650a1946573925363727652423194505273917321739753905353415041403132706072437150717031
private theorem box27919_2_gram58_checked : box27919_2_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram57_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram58_run (by decide +kernel)

private def box27919_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram57_right.bind (run row27919Orientation.signs 20 0xa1949450503150879083987385735273917397539871534140313270917381738073975343717031))).map Grid.toRows)
private def box27919_2_gram59_run0 : Option (Grid 12) := box27919_2_gram59_run0Rows.map Grid.ofRows
private theorem box27919_2_gram59_run0_eq : (box27919_2_gram57_right.bind (run row27919Orientation.signs 20 0xa1949450503150879083987385735273917397539871534140313270917381738073975343717031)) = box27919_2_gram59_run0 := by decide +kernel

private theorem box27919_2_gram59_run : box27919_2_gram57_right.bind (run row27919Orientation.signs 20 0xa1949450503150879083987385735273917397539871534140313270917381738073975343717031) = box27919_2_gram59_run0 :=
  box27919_2_gram59_run0_eq

private def box27919_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram59_run0 0 0 1 7 (-68949903311975) false).map Grid.toRows)
private def box27919_2_gram59_left : Option (Grid 12) := box27919_2_gram59_leftRows.map Grid.ofRows
private theorem box27919_2_gram59_left_eq : splitChild? row27919Orientation.signs box27919_2_gram59_run0 0 0 1 7 (-68949903311975) false = box27919_2_gram59_left := by decide +kernel

private def box27919_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram59_run0 0 0 1 7 (-68949903311975) true).map Grid.toRows)
private def box27919_2_gram59_right : Option (Grid 12) := box27919_2_gram59_rightRows.map Grid.ofRows
private theorem box27919_2_gram59_right_eq : splitChild? row27919Orientation.signs box27919_2_gram59_run0 0 0 1 7 (-68949903311975) true = box27919_2_gram59_right := by decide +kernel

private def box27919_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram59_left.bind (run row27919Orientation.signs 8 0x32a5a395a574a791a194945354714371))).map Grid.toRows)
private def box27919_2_gram60_run0 : Option (Grid 12) := box27919_2_gram60_run0Rows.map Grid.ofRows
private theorem box27919_2_gram60_run0_eq : (box27919_2_gram59_left.bind (run row27919Orientation.signs 8 0x32a5a395a574a791a194945354714371)) = box27919_2_gram60_run0 := by decide +kernel

private theorem box27919_2_gram60_run : box27919_2_gram59_left.bind (run row27919Orientation.signs 8 0x32a5a395a574a791a194945354714371) = box27919_2_gram60_run0 :=
  box27919_2_gram60_run0_eq

def box27919_2_gram60 : Tree 12 := .close 8 0x32a5a395a574a791a194945354714371
private theorem box27919_2_gram60_checked : box27919_2_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram59_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram60_run (by decide +kernel)

private def box27919_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram59_right.bind (run row27919Orientation.signs 10 0xa5323271a231213032a5a395a574a174a7915471))).map Grid.toRows)
private def box27919_2_gram61_run0 : Option (Grid 12) := box27919_2_gram61_run0Rows.map Grid.ofRows
private theorem box27919_2_gram61_run0_eq : (box27919_2_gram59_right.bind (run row27919Orientation.signs 10 0xa5323271a231213032a5a395a574a174a7915471)) = box27919_2_gram61_run0 := by decide +kernel

private theorem box27919_2_gram61_run : box27919_2_gram59_right.bind (run row27919Orientation.signs 10 0xa5323271a231213032a5a395a574a174a7915471) = box27919_2_gram61_run0 :=
  box27919_2_gram61_run0_eq

def box27919_2_gram61 : Tree 12 := .close 10 0xa5323271a231213032a5a395a574a174a7915471
private theorem box27919_2_gram61_checked : box27919_2_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram59_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram61_run (by decide +kernel)

def box27919_2_gram59 : Tree 12 := .split 20 0xa1949450503150879083987385735273917397539871534140313270917381738073975343717031 1 7 (-68949903311975) box27919_2_gram60 box27919_2_gram61
private theorem box27919_2_gram59_checked : box27919_2_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram57_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram59_run box27919_2_gram59_left_eq box27919_2_gram59_right_eq box27919_2_gram60_checked box27919_2_gram61_checked

def box27919_2_gram57 : Tree 12 := .split 3 0x534154714371 3 7 (51217778849278) box27919_2_gram58 box27919_2_gram59
private theorem box27919_2_gram57_checked : box27919_2_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram53_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram57_run box27919_2_gram57_left_eq box27919_2_gram57_right_eq box27919_2_gram58_checked box27919_2_gram59_checked

def box27919_2_gram53 : Tree 12 := .split 2 0x94759753 1 7 (-74860611466207) box27919_2_gram54 box27919_2_gram57
private theorem box27919_2_gram53_checked : box27919_2_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram45_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram53_run box27919_2_gram53_left_eq box27919_2_gram53_right_eq box27919_2_gram54_checked box27919_2_gram57_checked

def box27919_2_gram45 : Tree 12 := .split 3 0x854143755471 3 7 (39396362540814) box27919_2_gram46 box27919_2_gram53
private theorem box27919_2_gram45_checked : box27919_2_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram45_run box27919_2_gram45_left_eq box27919_2_gram45_right_eq box27919_2_gram46_checked box27919_2_gram53_checked

def box27919_2_gram29 : Tree 12 := .split 1 0x9783 1 7 (-86682027774671) box27919_2_gram30 box27919_2_gram45
theorem box27919_2_gram29_checked : box27919_2_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram29_run box27919_2_gram29_left_eq box27919_2_gram29_right_eq box27919_2_gram30_checked box27919_2_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
