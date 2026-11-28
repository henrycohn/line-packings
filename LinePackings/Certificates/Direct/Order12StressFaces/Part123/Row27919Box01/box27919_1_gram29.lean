module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box01.Bounds

/-! # Gram checks for row 27919 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram28_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_1_gram29_run0 : Option (Grid 12) := box27919_1_gram29_run0Rows.map Grid.ofRows
private theorem box27919_1_gram29_run0_eq : (box27919_1_gram28_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_1_gram29_run0 := by decide +kernel

private theorem box27919_1_gram29_run : box27919_1_gram28_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_1_gram29_run0 :=
  box27919_1_gram29_run0_eq

private def box27919_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram29_run0 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27919_1_gram29_left : Option (Grid 12) := box27919_1_gram29_leftRows.map Grid.ofRows
private theorem box27919_1_gram29_left_eq : splitChild? row27919Orientation.signs box27919_1_gram29_run0 0 0 1 7 (-85872992000668) false = box27919_1_gram29_left := by decide +kernel

private def box27919_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram29_run0 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27919_1_gram29_right : Option (Grid 12) := box27919_1_gram29_rightRows.map Grid.ofRows
private theorem box27919_1_gram29_right_eq : splitChild? row27919Orientation.signs box27919_1_gram29_run0 0 0 1 7 (-85872992000668) true = box27919_1_gram29_right := by decide +kernel

private def box27919_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram29_left.bind (run row27919Orientation.signs 3 0x945043755471))).map Grid.toRows)
private def box27919_1_gram30_run0 : Option (Grid 12) := box27919_1_gram30_run0Rows.map Grid.ofRows
private theorem box27919_1_gram30_run0_eq : (box27919_1_gram29_left.bind (run row27919Orientation.signs 3 0x945043755471)) = box27919_1_gram30_run0 := by decide +kernel

private theorem box27919_1_gram30_run : box27919_1_gram29_left.bind (run row27919Orientation.signs 3 0x945043755471) = box27919_1_gram30_run0 :=
  box27919_1_gram30_run0_eq

private def box27919_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram30_run0 0 0 3 7 (38411486819982) false).map Grid.toRows)
private def box27919_1_gram30_left : Option (Grid 12) := box27919_1_gram30_leftRows.map Grid.ofRows
private theorem box27919_1_gram30_left_eq : splitChild? row27919Orientation.signs box27919_1_gram30_run0 0 0 3 7 (38411486819982) false = box27919_1_gram30_left := by decide +kernel

private def box27919_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram30_run0 0 0 3 7 (38411486819982) true).map Grid.toRows)
private def box27919_1_gram30_right : Option (Grid 12) := box27919_1_gram30_rightRows.map Grid.ofRows
private theorem box27919_1_gram30_right_eq : splitChild? row27919Orientation.signs box27919_1_gram30_run0 0 0 3 7 (38411486819982) true = box27919_1_gram30_right := by decide +kernel

private theorem box27919_1_gram31_run : box27919_1_gram30_left.bind (run row27919Orientation.signs 0 0x0) = box27919_1_gram30_left :=
  run_from_zero row27919Orientation.signs 0 box27919_1_gram30_left

private def box27919_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram30_left 0 0 1 7 (-97738368295839) false).map Grid.toRows)
private def box27919_1_gram31_left : Option (Grid 12) := box27919_1_gram31_leftRows.map Grid.ofRows
private theorem box27919_1_gram31_left_eq : splitChild? row27919Orientation.signs box27919_1_gram30_left 0 0 1 7 (-97738368295839) false = box27919_1_gram31_left := by decide +kernel

private def box27919_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram30_left 0 0 1 7 (-97738368295839) true).map Grid.toRows)
private def box27919_1_gram31_right : Option (Grid 12) := box27919_1_gram31_rightRows.map Grid.ofRows
private theorem box27919_1_gram31_right_eq : splitChild? row27919Orientation.signs box27919_1_gram30_left 0 0 1 7 (-97738368295839) true = box27919_1_gram31_right := by decide +kernel

private def box27919_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram31_left.bind (run row27919Orientation.signs 2 0x54715371))).map Grid.toRows)
private def box27919_1_gram32_run0 : Option (Grid 12) := box27919_1_gram32_run0Rows.map Grid.ofRows
private theorem box27919_1_gram32_run0_eq : (box27919_1_gram31_left.bind (run row27919Orientation.signs 2 0x54715371)) = box27919_1_gram32_run0 := by decide +kernel

private theorem box27919_1_gram32_run : box27919_1_gram31_left.bind (run row27919Orientation.signs 2 0x54715371) = box27919_1_gram32_run0 :=
  box27919_1_gram32_run0_eq

private def box27919_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram32_run0 0 0 3 7 (26546110524811) false).map Grid.toRows)
private def box27919_1_gram32_left : Option (Grid 12) := box27919_1_gram32_leftRows.map Grid.ofRows
private theorem box27919_1_gram32_left_eq : splitChild? row27919Orientation.signs box27919_1_gram32_run0 0 0 3 7 (26546110524811) false = box27919_1_gram32_left := by decide +kernel

private def box27919_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram32_run0 0 0 3 7 (26546110524811) true).map Grid.toRows)
private def box27919_1_gram32_right : Option (Grid 12) := box27919_1_gram32_rightRows.map Grid.ofRows
private theorem box27919_1_gram32_right_eq : splitChild? row27919Orientation.signs box27919_1_gram32_run0 0 0 3 7 (26546110524811) true = box27919_1_gram32_right := by decide +kernel

private def box27919_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram32_left.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_1_gram33_run0 : Option (Grid 12) := box27919_1_gram33_run0Rows.map Grid.ofRows
private theorem box27919_1_gram33_run0_eq : (box27919_1_gram32_left.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031)) = box27919_1_gram33_run0 := by decide +kernel

private theorem box27919_1_gram33_run : box27919_1_gram32_left.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031) = box27919_1_gram33_run0 :=
  box27919_1_gram33_run0_eq

def box27919_1_gram33 : Tree 12 := .close 12 0x32a5a395a5745273a7913270a19491739753945343717031
private theorem box27919_1_gram33_checked : box27919_1_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram33_run (by decide +kernel)

private def box27919_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram32_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_1_gram34_run0 : Option (Grid 12) := box27919_1_gram34_run0Rows.map Grid.ofRows
private theorem box27919_1_gram34_run0_eq : (box27919_1_gram32_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739753945343717031)) = box27919_1_gram34_run0 := by decide +kernel

private theorem box27919_1_gram34_run : box27919_1_gram32_right.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739753945343717031) = box27919_1_gram34_run0 :=
  box27919_1_gram34_run0_eq

def box27919_1_gram34 : Tree 12 := .close 13 0x32a5a395a5745273a79153413270a19491739753945343717031
private theorem box27919_1_gram34_checked : box27919_1_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram34_run (by decide +kernel)

def box27919_1_gram32 : Tree 12 := .split 2 0x54715371 3 7 (26546110524811) box27919_1_gram33 box27919_1_gram34
private theorem box27919_1_gram32_checked : box27919_1_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram31_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram32_run box27919_1_gram32_left_eq box27919_1_gram32_right_eq box27919_1_gram33_checked box27919_1_gram34_checked

private def box27919_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram31_right.bind (run row27919Orientation.signs 4 0x9453534154714371))).map Grid.toRows)
private def box27919_1_gram35_run0 : Option (Grid 12) := box27919_1_gram35_run0Rows.map Grid.ofRows
private theorem box27919_1_gram35_run0_eq : (box27919_1_gram31_right.bind (run row27919Orientation.signs 4 0x9453534154714371)) = box27919_1_gram35_run0 := by decide +kernel

private theorem box27919_1_gram35_run : box27919_1_gram31_right.bind (run row27919Orientation.signs 4 0x9453534154714371) = box27919_1_gram35_run0 :=
  box27919_1_gram35_run0_eq

private def box27919_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram35_run0 0 0 3 7 (26546110524811) false).map Grid.toRows)
private def box27919_1_gram35_left : Option (Grid 12) := box27919_1_gram35_leftRows.map Grid.ofRows
private theorem box27919_1_gram35_left_eq : splitChild? row27919Orientation.signs box27919_1_gram35_run0 0 0 3 7 (26546110524811) false = box27919_1_gram35_left := by decide +kernel

private def box27919_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram35_run0 0 0 3 7 (26546110524811) true).map Grid.toRows)
private def box27919_1_gram35_right : Option (Grid 12) := box27919_1_gram35_rightRows.map Grid.ofRows
private theorem box27919_1_gram35_right_eq : splitChild? row27919Orientation.signs box27919_1_gram35_run0 0 0 3 7 (26546110524811) true = box27919_1_gram35_right := by decide +kernel

private def box27919_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram35_left.bind (run row27919Orientation.signs 9 0x32a5a395a574a7913270a194917397537031))).map Grid.toRows)
private def box27919_1_gram36_run0 : Option (Grid 12) := box27919_1_gram36_run0Rows.map Grid.ofRows
private theorem box27919_1_gram36_run0_eq : (box27919_1_gram35_left.bind (run row27919Orientation.signs 9 0x32a5a395a574a7913270a194917397537031)) = box27919_1_gram36_run0 := by decide +kernel

private theorem box27919_1_gram36_run : box27919_1_gram35_left.bind (run row27919Orientation.signs 9 0x32a5a395a574a7913270a194917397537031) = box27919_1_gram36_run0 :=
  box27919_1_gram36_run0_eq

def box27919_1_gram36 : Tree 12 := .close 9 0x32a5a395a574a7913270a194917397537031
private theorem box27919_1_gram36_checked : box27919_1_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram36_run (by decide +kernel)

private def box27919_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram35_right.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913270a194917397537031))).map Grid.toRows)
private def box27919_1_gram37_run0 : Option (Grid 12) := box27919_1_gram37_run0Rows.map Grid.ofRows
private theorem box27919_1_gram37_run0_eq : (box27919_1_gram35_right.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913270a194917397537031)) = box27919_1_gram37_run0 := by decide +kernel

private theorem box27919_1_gram37_run : box27919_1_gram35_right.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913270a194917397537031) = box27919_1_gram37_run0 :=
  box27919_1_gram37_run0_eq

def box27919_1_gram37 : Tree 12 := .close 10 0x32a5a395a5745273a7913270a194917397537031
private theorem box27919_1_gram37_checked : box27919_1_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram37_run (by decide +kernel)

def box27919_1_gram35 : Tree 12 := .split 4 0x9453534154714371 3 7 (26546110524811) box27919_1_gram36 box27919_1_gram37
private theorem box27919_1_gram35_checked : box27919_1_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram31_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram35_run box27919_1_gram35_left_eq box27919_1_gram35_right_eq box27919_1_gram36_checked box27919_1_gram37_checked

def box27919_1_gram31 : Tree 12 := .split 0 0x0 1 7 (-97738368295839) box27919_1_gram32 box27919_1_gram35
private theorem box27919_1_gram31_checked : box27919_1_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram30_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram31_run box27919_1_gram31_left_eq box27919_1_gram31_right_eq box27919_1_gram32_checked box27919_1_gram35_checked

private theorem box27919_1_gram38_run : box27919_1_gram30_right.bind (run row27919Orientation.signs 0 0x0) = box27919_1_gram30_right :=
  run_from_zero row27919Orientation.signs 0 box27919_1_gram30_right

private def box27919_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram30_right 0 0 1 7 (-97738368295839) false).map Grid.toRows)
private def box27919_1_gram38_left : Option (Grid 12) := box27919_1_gram38_leftRows.map Grid.ofRows
private theorem box27919_1_gram38_left_eq : splitChild? row27919Orientation.signs box27919_1_gram30_right 0 0 1 7 (-97738368295839) false = box27919_1_gram38_left := by decide +kernel

private def box27919_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram30_right 0 0 1 7 (-97738368295839) true).map Grid.toRows)
private def box27919_1_gram38_right : Option (Grid 12) := box27919_1_gram38_rightRows.map Grid.ofRows
private theorem box27919_1_gram38_right_eq : splitChild? row27919Orientation.signs box27919_1_gram30_right 0 0 1 7 (-97738368295839) true = box27919_1_gram38_right := by decide +kernel

private def box27919_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram38_left.bind (run row27919Orientation.signs 32 0xa073a7637092a372a062a7323271a731a721a7402130632092a532a5a39563a46084a574a1745273a25392539053a54376a264a2a072425153415041a731a03140315021213032a5a395a574a1745273a253a543a73132a5a3954375a574a174a79153414375a1945273917397539453915384715341327081738073547143717031))).map Grid.toRows)
private def box27919_1_gram39_run0 : Option (Grid 12) := box27919_1_gram39_run0Rows.map Grid.ofRows
private theorem box27919_1_gram39_run0_eq : (box27919_1_gram38_left.bind (run row27919Orientation.signs 32 0xa073a7637092a372a062a7323271a731a721a7402130632092a532a5a39563a46084a574a1745273a25392539053a54376a264a2a072425153415041a731a03140315021213032a5a395a574a1745273a253a543a73132a5a3954375a574a174a79153414375a1945273917397539453915384715341327081738073547143717031)) = box27919_1_gram39_run0 := by decide +kernel

private def box27919_1_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram39_run0.bind (run row27919Orientation.signs 32 0xa073a7637092a372a062a7323271a731a721a7402130632092a532a5a39563a46084a574a1745273a25392539053a54376a264a2a072425153415041a731a0314031))).map Grid.toRows)
private def box27919_1_gram39_run32 : Option (Grid 12) := box27919_1_gram39_run32Rows.map Grid.ofRows
private theorem box27919_1_gram39_run32_eq : (box27919_1_gram39_run0.bind (run row27919Orientation.signs 32 0xa073a7637092a372a062a7323271a731a721a7402130632092a532a5a39563a46084a574a1745273a25392539053a54376a264a2a072425153415041a731a0314031)) = box27919_1_gram39_run32 := by decide +kernel

private def box27919_1_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram39_run32.bind (run row27919Orientation.signs 1 0xa073))).map Grid.toRows)
private def box27919_1_gram39_run64 : Option (Grid 12) := box27919_1_gram39_run64Rows.map Grid.ofRows
private theorem box27919_1_gram39_run64_eq : (box27919_1_gram39_run32.bind (run row27919Orientation.signs 1 0xa073)) = box27919_1_gram39_run64 := by decide +kernel

private theorem box27919_1_gram39_run : box27919_1_gram38_left.bind (run row27919Orientation.signs 65 0xa073a7637092a372a062a7323271a731a721a7402130632092a532a5a39563a46084a574a1745273a25392539053a54376a264a2a072425153415041a731a03140315021213032a5a395a574a1745273a253a543a73132a5a3954375a574a174a79153414375a1945273917397539453915384715341327081738073547143717031) = box27919_1_gram39_run64 :=
  run_from_eq row27919Orientation.signs 32 33 0xa073a7637092a372a062a7323271a731a721a7402130632092a532a5a39563a46084a574a1745273a25392539053a54376a264a2a072425153415041a731a03140315021213032a5a395a574a1745273a253a543a73132a5a3954375a574a174a79153414375a1945273917397539453915384715341327081738073547143717031 box27919_1_gram39_run0_eq (run_from_eq row27919Orientation.signs 32 1 0xa073a7637092a372a062a7323271a731a721a7402130632092a532a5a39563a46084a574a1745273a25392539053a54376a264a2a072425153415041a731a0314031 box27919_1_gram39_run32_eq (box27919_1_gram39_run64_eq))

def box27919_1_gram39 : Tree 12 := .close 65 0xa073a7637092a372a062a7323271a731a721a7402130632092a532a5a39563a46084a574a1745273a25392539053a54376a264a2a072425153415041a731a03140315021213032a5a395a574a1745273a253a543a73132a5a3954375a574a174a79153414375a1945273917397539453915384715341327081738073547143717031
private theorem box27919_1_gram39_checked : box27919_1_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram39_run (by decide +kernel)

private def box27919_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram38_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_1_gram40_run0 : Option (Grid 12) := box27919_1_gram40_run0Rows.map Grid.ofRows
private theorem box27919_1_gram40_run0_eq : (box27919_1_gram38_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_1_gram40_run0 := by decide +kernel

private theorem box27919_1_gram40_run : box27919_1_gram38_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_1_gram40_run0 :=
  box27919_1_gram40_run0_eq

private def box27919_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram40_run0 0 0 3 7 (50276863115153) false).map Grid.toRows)
private def box27919_1_gram40_left : Option (Grid 12) := box27919_1_gram40_leftRows.map Grid.ofRows
private theorem box27919_1_gram40_left_eq : splitChild? row27919Orientation.signs box27919_1_gram40_run0 0 0 3 7 (50276863115153) false = box27919_1_gram40_left := by decide +kernel

private def box27919_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram40_run0 0 0 3 7 (50276863115153) true).map Grid.toRows)
private def box27919_1_gram40_right : Option (Grid 12) := box27919_1_gram40_rightRows.map Grid.ofRows
private theorem box27919_1_gram40_right_eq : splitChild? row27919Orientation.signs box27919_1_gram40_run0 0 0 3 7 (50276863115153) true = box27919_1_gram40_right := by decide +kernel

private def box27919_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram40_left.bind (run row27919Orientation.signs 10 0x32a5a395a574a7913270a1949173975394537031))).map Grid.toRows)
private def box27919_1_gram41_run0 : Option (Grid 12) := box27919_1_gram41_run0Rows.map Grid.ofRows
private theorem box27919_1_gram41_run0_eq : (box27919_1_gram40_left.bind (run row27919Orientation.signs 10 0x32a5a395a574a7913270a1949173975394537031)) = box27919_1_gram41_run0 := by decide +kernel

private theorem box27919_1_gram41_run : box27919_1_gram40_left.bind (run row27919Orientation.signs 10 0x32a5a395a574a7913270a1949173975394537031) = box27919_1_gram41_run0 :=
  box27919_1_gram41_run0_eq

def box27919_1_gram41 : Tree 12 := .close 10 0x32a5a395a574a7913270a1949173975394537031
private theorem box27919_1_gram41_checked : box27919_1_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram40_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram41_run (by decide +kernel)

private def box27919_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram40_right.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_1_gram42_run0 : Option (Grid 12) := box27919_1_gram42_run0Rows.map Grid.ofRows
private theorem box27919_1_gram42_run0_eq : (box27919_1_gram40_right.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031)) = box27919_1_gram42_run0 := by decide +kernel

private theorem box27919_1_gram42_run : box27919_1_gram40_right.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031) = box27919_1_gram42_run0 :=
  box27919_1_gram42_run0_eq

def box27919_1_gram42 : Tree 12 := .close 12 0x32a5a395a5745273a7913270a19491739753945343717031
private theorem box27919_1_gram42_checked : box27919_1_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram42_run (by decide +kernel)

def box27919_1_gram40 : Tree 12 := .split 3 0x534154714371 3 7 (50276863115153) box27919_1_gram41 box27919_1_gram42
private theorem box27919_1_gram40_checked : box27919_1_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram38_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram40_run box27919_1_gram40_left_eq box27919_1_gram40_right_eq box27919_1_gram41_checked box27919_1_gram42_checked

def box27919_1_gram38 : Tree 12 := .split 0 0x0 1 7 (-97738368295839) box27919_1_gram39 box27919_1_gram40
private theorem box27919_1_gram38_checked : box27919_1_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram30_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram38_run box27919_1_gram38_left_eq box27919_1_gram38_right_eq box27919_1_gram39_checked box27919_1_gram40_checked

def box27919_1_gram30 : Tree 12 := .split 3 0x945043755471 3 7 (38411486819982) box27919_1_gram31 box27919_1_gram38
private theorem box27919_1_gram30_checked : box27919_1_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram30_run box27919_1_gram30_left_eq box27919_1_gram30_right_eq box27919_1_gram31_checked box27919_1_gram38_checked

private def box27919_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram29_right.bind (run row27919Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27919_1_gram43_run0 : Option (Grid 12) := box27919_1_gram43_run0Rows.map Grid.ofRows
private theorem box27919_1_gram43_run0_eq : (box27919_1_gram29_right.bind (run row27919Orientation.signs 2 0x43755471)) = box27919_1_gram43_run0 := by decide +kernel

private theorem box27919_1_gram43_run : box27919_1_gram29_right.bind (run row27919Orientation.signs 2 0x43755471) = box27919_1_gram43_run0 :=
  box27919_1_gram43_run0_eq

private def box27919_1_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram43_run0 0 0 3 7 (38411486819982) false).map Grid.toRows)
private def box27919_1_gram43_left : Option (Grid 12) := box27919_1_gram43_leftRows.map Grid.ofRows
private theorem box27919_1_gram43_left_eq : splitChild? row27919Orientation.signs box27919_1_gram43_run0 0 0 3 7 (38411486819982) false = box27919_1_gram43_left := by decide +kernel

private def box27919_1_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram43_run0 0 0 3 7 (38411486819982) true).map Grid.toRows)
private def box27919_1_gram43_right : Option (Grid 12) := box27919_1_gram43_rightRows.map Grid.ofRows
private theorem box27919_1_gram43_right_eq : splitChild? row27919Orientation.signs box27919_1_gram43_run0 0 0 3 7 (38411486819982) true = box27919_1_gram43_right := by decide +kernel

private theorem box27919_1_gram44_run : box27919_1_gram43_left.bind (run row27919Orientation.signs 0 0x0) = box27919_1_gram43_left :=
  run_from_zero row27919Orientation.signs 0 box27919_1_gram43_left

private def box27919_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram43_left 0 0 1 7 (-74007615705497) false).map Grid.toRows)
private def box27919_1_gram44_left : Option (Grid 12) := box27919_1_gram44_leftRows.map Grid.ofRows
private theorem box27919_1_gram44_left_eq : splitChild? row27919Orientation.signs box27919_1_gram43_left 0 0 1 7 (-74007615705497) false = box27919_1_gram44_left := by decide +kernel

private def box27919_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram43_left 0 0 1 7 (-74007615705497) true).map Grid.toRows)
private def box27919_1_gram44_right : Option (Grid 12) := box27919_1_gram44_rightRows.map Grid.ofRows
private theorem box27919_1_gram44_right_eq : splitChild? row27919Orientation.signs box27919_1_gram43_left 0 0 1 7 (-74007615705497) true = box27919_1_gram44_right := by decide +kernel

private def box27919_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram44_left.bind (run row27919Orientation.signs 6 0x945032505041403154714371))).map Grid.toRows)
private def box27919_1_gram45_run0 : Option (Grid 12) := box27919_1_gram45_run0Rows.map Grid.ofRows
private theorem box27919_1_gram45_run0_eq : (box27919_1_gram44_left.bind (run row27919Orientation.signs 6 0x945032505041403154714371)) = box27919_1_gram45_run0 := by decide +kernel

private theorem box27919_1_gram45_run : box27919_1_gram44_left.bind (run row27919Orientation.signs 6 0x945032505041403154714371) = box27919_1_gram45_run0 :=
  box27919_1_gram45_run0_eq

private def box27919_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram45_run0 0 0 3 7 (26546110524811) false).map Grid.toRows)
private def box27919_1_gram45_left : Option (Grid 12) := box27919_1_gram45_leftRows.map Grid.ofRows
private theorem box27919_1_gram45_left_eq : splitChild? row27919Orientation.signs box27919_1_gram45_run0 0 0 3 7 (26546110524811) false = box27919_1_gram45_left := by decide +kernel

private def box27919_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram45_run0 0 0 3 7 (26546110524811) true).map Grid.toRows)
private def box27919_1_gram45_right : Option (Grid 12) := box27919_1_gram45_rightRows.map Grid.ofRows
private theorem box27919_1_gram45_right_eq : splitChild? row27919Orientation.signs box27919_1_gram45_run0 0 0 3 7 (26546110524811) true = box27919_1_gram45_right := by decide +kernel

private def box27919_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram45_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913210a19452739173217397535371))).map Grid.toRows)
private def box27919_1_gram46_run0 : Option (Grid 12) := box27919_1_gram46_run0Rows.map Grid.ofRows
private theorem box27919_1_gram46_run0_eq : (box27919_1_gram45_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913210a19452739173217397535371)) = box27919_1_gram46_run0 := by decide +kernel

private theorem box27919_1_gram46_run : box27919_1_gram45_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913210a19452739173217397535371) = box27919_1_gram46_run0 :=
  box27919_1_gram46_run0_eq

def box27919_1_gram46 : Tree 12 := .close 11 0x32a5a395a574a7913210a19452739173217397535371
private theorem box27919_1_gram46_checked : box27919_1_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram45_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram46_run (by decide +kernel)

private def box27919_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram45_right.bind (run row27919Orientation.signs 10 0x32a5a395a574a7913250a1945273917397535371))).map Grid.toRows)
private def box27919_1_gram47_run0 : Option (Grid 12) := box27919_1_gram47_run0Rows.map Grid.ofRows
private theorem box27919_1_gram47_run0_eq : (box27919_1_gram45_right.bind (run row27919Orientation.signs 10 0x32a5a395a574a7913250a1945273917397535371)) = box27919_1_gram47_run0 := by decide +kernel

private theorem box27919_1_gram47_run : box27919_1_gram45_right.bind (run row27919Orientation.signs 10 0x32a5a395a574a7913250a1945273917397535371) = box27919_1_gram47_run0 :=
  box27919_1_gram47_run0_eq

def box27919_1_gram47 : Tree 12 := .close 10 0x32a5a395a574a7913250a1945273917397535371
private theorem box27919_1_gram47_checked : box27919_1_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram45_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram47_run (by decide +kernel)

def box27919_1_gram45 : Tree 12 := .split 6 0x945032505041403154714371 3 7 (26546110524811) box27919_1_gram46 box27919_1_gram47
private theorem box27919_1_gram45_checked : box27919_1_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram44_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram45_run box27919_1_gram45_left_eq box27919_1_gram45_right_eq box27919_1_gram46_checked box27919_1_gram47_checked

private def box27919_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram44_right.bind (run row27919Orientation.signs 7 0x9450504140313270547143717031))).map Grid.toRows)
private def box27919_1_gram48_run0 : Option (Grid 12) := box27919_1_gram48_run0Rows.map Grid.ofRows
private theorem box27919_1_gram48_run0_eq : (box27919_1_gram44_right.bind (run row27919Orientation.signs 7 0x9450504140313270547143717031)) = box27919_1_gram48_run0 := by decide +kernel

private theorem box27919_1_gram48_run : box27919_1_gram44_right.bind (run row27919Orientation.signs 7 0x9450504140313270547143717031) = box27919_1_gram48_run0 :=
  box27919_1_gram48_run0_eq

private def box27919_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram48_run0 0 0 3 7 (26546110524811) false).map Grid.toRows)
private def box27919_1_gram48_left : Option (Grid 12) := box27919_1_gram48_leftRows.map Grid.ofRows
private theorem box27919_1_gram48_left_eq : splitChild? row27919Orientation.signs box27919_1_gram48_run0 0 0 3 7 (26546110524811) false = box27919_1_gram48_left := by decide +kernel

private def box27919_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram48_run0 0 0 3 7 (26546110524811) true).map Grid.toRows)
private def box27919_1_gram48_right : Option (Grid 12) := box27919_1_gram48_rightRows.map Grid.ofRows
private theorem box27919_1_gram48_right_eq : splitChild? row27919Orientation.signs box27919_1_gram48_run0 0 0 3 7 (26546110524811) true = box27919_1_gram48_right := by decide +kernel

private def box27919_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram48_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913210a1949173217397535371))).map Grid.toRows)
private def box27919_1_gram49_run0 : Option (Grid 12) := box27919_1_gram49_run0Rows.map Grid.ofRows
private theorem box27919_1_gram49_run0_eq : (box27919_1_gram48_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913210a1949173217397535371)) = box27919_1_gram49_run0 := by decide +kernel

private theorem box27919_1_gram49_run : box27919_1_gram48_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913210a1949173217397535371) = box27919_1_gram49_run0 :=
  box27919_1_gram49_run0_eq

def box27919_1_gram49 : Tree 12 := .close 11 0x32a5a395a5745273a7913210a1949173217397535371
private theorem box27919_1_gram49_checked : box27919_1_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram48_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram49_run (by decide +kernel)

private def box27919_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram48_right.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913210a1949173217397535371))).map Grid.toRows)
private def box27919_1_gram50_run0 : Option (Grid 12) := box27919_1_gram50_run0Rows.map Grid.ofRows
private theorem box27919_1_gram50_run0_eq : (box27919_1_gram48_right.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913210a1949173217397535371)) = box27919_1_gram50_run0 := by decide +kernel

private theorem box27919_1_gram50_run : box27919_1_gram48_right.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913210a1949173217397535371) = box27919_1_gram50_run0 :=
  box27919_1_gram50_run0_eq

def box27919_1_gram50 : Tree 12 := .close 11 0x32a5a395a5745273a7913210a1949173217397535371
private theorem box27919_1_gram50_checked : box27919_1_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram48_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram50_run (by decide +kernel)

def box27919_1_gram48 : Tree 12 := .split 7 0x9450504140313270547143717031 3 7 (26546110524811) box27919_1_gram49 box27919_1_gram50
private theorem box27919_1_gram48_checked : box27919_1_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram44_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram48_run box27919_1_gram48_left_eq box27919_1_gram48_right_eq box27919_1_gram49_checked box27919_1_gram50_checked

def box27919_1_gram44 : Tree 12 := .split 0 0x0 1 7 (-74007615705497) box27919_1_gram45 box27919_1_gram48
private theorem box27919_1_gram44_checked : box27919_1_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram43_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram44_run box27919_1_gram44_left_eq box27919_1_gram44_right_eq box27919_1_gram45_checked box27919_1_gram48_checked

private def box27919_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram43_right.bind (run row27919Orientation.signs 2 0x94759753))).map Grid.toRows)
private def box27919_1_gram51_run0 : Option (Grid 12) := box27919_1_gram51_run0Rows.map Grid.ofRows
private theorem box27919_1_gram51_run0_eq : (box27919_1_gram43_right.bind (run row27919Orientation.signs 2 0x94759753)) = box27919_1_gram51_run0 := by decide +kernel

private theorem box27919_1_gram51_run : box27919_1_gram43_right.bind (run row27919Orientation.signs 2 0x94759753) = box27919_1_gram51_run0 :=
  box27919_1_gram51_run0_eq

private def box27919_1_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram51_run0 0 0 1 7 (-74007615705497) false).map Grid.toRows)
private def box27919_1_gram51_left : Option (Grid 12) := box27919_1_gram51_leftRows.map Grid.ofRows
private theorem box27919_1_gram51_left_eq : splitChild? row27919Orientation.signs box27919_1_gram51_run0 0 0 1 7 (-74007615705497) false = box27919_1_gram51_left := by decide +kernel

private def box27919_1_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram51_run0 0 0 1 7 (-74007615705497) true).map Grid.toRows)
private def box27919_1_gram51_right : Option (Grid 12) := box27919_1_gram51_rightRows.map Grid.ofRows
private theorem box27919_1_gram51_right_eq : splitChild? row27919Orientation.signs box27919_1_gram51_run0 0 0 1 7 (-74007615705497) true = box27919_1_gram51_right := by decide +kernel

private def box27919_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram51_left.bind (run row27919Orientation.signs 4 0x5341547143717031))).map Grid.toRows)
private def box27919_1_gram52_run0 : Option (Grid 12) := box27919_1_gram52_run0Rows.map Grid.ofRows
private theorem box27919_1_gram52_run0_eq : (box27919_1_gram51_left.bind (run row27919Orientation.signs 4 0x5341547143717031)) = box27919_1_gram52_run0 := by decide +kernel

private theorem box27919_1_gram52_run : box27919_1_gram51_left.bind (run row27919Orientation.signs 4 0x5341547143717031) = box27919_1_gram52_run0 :=
  box27919_1_gram52_run0_eq

private def box27919_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram52_run0 0 0 3 7 (50276863115153) false).map Grid.toRows)
private def box27919_1_gram52_left : Option (Grid 12) := box27919_1_gram52_leftRows.map Grid.ofRows
private theorem box27919_1_gram52_left_eq : splitChild? row27919Orientation.signs box27919_1_gram52_run0 0 0 3 7 (50276863115153) false = box27919_1_gram52_left := by decide +kernel

private def box27919_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram52_run0 0 0 3 7 (50276863115153) true).map Grid.toRows)
private def box27919_1_gram52_right : Option (Grid 12) := box27919_1_gram52_rightRows.map Grid.ofRows
private theorem box27919_1_gram52_right_eq : splitChild? row27919Orientation.signs box27919_1_gram52_run0 0 0 3 7 (50276863115153) true = box27919_1_gram52_right := by decide +kernel

private def box27919_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram52_left.bind (run row27919Orientation.signs 15 0x32a5a395a5745273a7913250a19452739173507397539453437170313270))).map Grid.toRows)
private def box27919_1_gram53_run0 : Option (Grid 12) := box27919_1_gram53_run0Rows.map Grid.ofRows
private theorem box27919_1_gram53_run0_eq : (box27919_1_gram52_left.bind (run row27919Orientation.signs 15 0x32a5a395a5745273a7913250a19452739173507397539453437170313270)) = box27919_1_gram53_run0 := by decide +kernel

private theorem box27919_1_gram53_run : box27919_1_gram52_left.bind (run row27919Orientation.signs 15 0x32a5a395a5745273a7913250a19452739173507397539453437170313270) = box27919_1_gram53_run0 :=
  box27919_1_gram53_run0_eq

def box27919_1_gram53 : Tree 12 := .close 15 0x32a5a395a5745273a7913250a19452739173507397539453437170313270
private theorem box27919_1_gram53_checked : box27919_1_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram52_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram53_run (by decide +kernel)

private def box27919_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram52_right.bind (run row27919Orientation.signs 23 0x329792a532a5a395a295a574a274527397539253a791534142313270a19452739173217397539453437170313270))).map Grid.toRows)
private def box27919_1_gram54_run0 : Option (Grid 12) := box27919_1_gram54_run0Rows.map Grid.ofRows
private theorem box27919_1_gram54_run0_eq : (box27919_1_gram52_right.bind (run row27919Orientation.signs 23 0x329792a532a5a395a295a574a274527397539253a791534142313270a19452739173217397539453437170313270)) = box27919_1_gram54_run0 := by decide +kernel

private theorem box27919_1_gram54_run : box27919_1_gram52_right.bind (run row27919Orientation.signs 23 0x329792a532a5a395a295a574a274527397539253a791534142313270a19452739173217397539453437170313270) = box27919_1_gram54_run0 :=
  box27919_1_gram54_run0_eq

def box27919_1_gram54 : Tree 12 := .close 23 0x329792a532a5a395a295a574a274527397539253a791534142313270a19452739173217397539453437170313270
private theorem box27919_1_gram54_checked : box27919_1_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram52_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram54_run (by decide +kernel)

def box27919_1_gram52 : Tree 12 := .split 4 0x5341547143717031 3 7 (50276863115153) box27919_1_gram53 box27919_1_gram54
private theorem box27919_1_gram52_checked : box27919_1_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram51_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram52_run box27919_1_gram52_left_eq box27919_1_gram52_right_eq box27919_1_gram53_checked box27919_1_gram54_checked

private def box27919_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram51_right.bind (run row27919Orientation.signs 8 0x90535341504140315471437150717031))).map Grid.toRows)
private def box27919_1_gram55_run0 : Option (Grid 12) := box27919_1_gram55_run0Rows.map Grid.ofRows
private theorem box27919_1_gram55_run0_eq : (box27919_1_gram51_right.bind (run row27919Orientation.signs 8 0x90535341504140315471437150717031)) = box27919_1_gram55_run0 := by decide +kernel

private theorem box27919_1_gram55_run : box27919_1_gram51_right.bind (run row27919Orientation.signs 8 0x90535341504140315471437150717031) = box27919_1_gram55_run0 :=
  box27919_1_gram55_run0_eq

private def box27919_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram55_run0 0 0 3 7 (50276863115153) false).map Grid.toRows)
private def box27919_1_gram55_left : Option (Grid 12) := box27919_1_gram55_leftRows.map Grid.ofRows
private theorem box27919_1_gram55_left_eq : splitChild? row27919Orientation.signs box27919_1_gram55_run0 0 0 3 7 (50276863115153) false = box27919_1_gram55_left := by decide +kernel

private def box27919_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_1_gram55_run0 0 0 3 7 (50276863115153) true).map Grid.toRows)
private def box27919_1_gram55_right : Option (Grid 12) := box27919_1_gram55_rightRows.map Grid.ofRows
private theorem box27919_1_gram55_right_eq : splitChild? row27919Orientation.signs box27919_1_gram55_run0 0 0 3 7 (50276863115153) true = box27919_1_gram55_right := by decide +kernel

private def box27919_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram55_left.bind (run row27919Orientation.signs 14 0x32a5a395a574a791a194527391739753534132709450507343717031))).map Grid.toRows)
private def box27919_1_gram56_run0 : Option (Grid 12) := box27919_1_gram56_run0Rows.map Grid.ofRows
private theorem box27919_1_gram56_run0_eq : (box27919_1_gram55_left.bind (run row27919Orientation.signs 14 0x32a5a395a574a791a194527391739753534132709450507343717031)) = box27919_1_gram56_run0 := by decide +kernel

private theorem box27919_1_gram56_run : box27919_1_gram55_left.bind (run row27919Orientation.signs 14 0x32a5a395a574a791a194527391739753534132709450507343717031) = box27919_1_gram56_run0 :=
  box27919_1_gram56_run0_eq

def box27919_1_gram56 : Tree 12 := .close 14 0x32a5a395a574a791a194527391739753534132709450507343717031
private theorem box27919_1_gram56_checked : box27919_1_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram55_left = true :=
  Tree.checkToFrom_close_eq box27919_1_gram56_run (by decide +kernel)

private def box27919_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_1_gram55_right.bind (run row27919Orientation.signs 16 0x732032a5a395a574a791a1949450527391735073975390535341437170313270))).map Grid.toRows)
private def box27919_1_gram57_run0 : Option (Grid 12) := box27919_1_gram57_run0Rows.map Grid.ofRows
private theorem box27919_1_gram57_run0_eq : (box27919_1_gram55_right.bind (run row27919Orientation.signs 16 0x732032a5a395a574a791a1949450527391735073975390535341437170313270)) = box27919_1_gram57_run0 := by decide +kernel

private theorem box27919_1_gram57_run : box27919_1_gram55_right.bind (run row27919Orientation.signs 16 0x732032a5a395a574a791a1949450527391735073975390535341437170313270) = box27919_1_gram57_run0 :=
  box27919_1_gram57_run0_eq

def box27919_1_gram57 : Tree 12 := .close 16 0x732032a5a395a574a791a1949450527391735073975390535341437170313270
private theorem box27919_1_gram57_checked : box27919_1_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram55_right = true :=
  Tree.checkToFrom_close_eq box27919_1_gram57_run (by decide +kernel)

def box27919_1_gram55 : Tree 12 := .split 8 0x90535341504140315471437150717031 3 7 (50276863115153) box27919_1_gram56 box27919_1_gram57
private theorem box27919_1_gram55_checked : box27919_1_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram51_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram55_run box27919_1_gram55_left_eq box27919_1_gram55_right_eq box27919_1_gram56_checked box27919_1_gram57_checked

def box27919_1_gram51 : Tree 12 := .split 2 0x94759753 1 7 (-74007615705497) box27919_1_gram52 box27919_1_gram55
private theorem box27919_1_gram51_checked : box27919_1_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram43_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram51_run box27919_1_gram51_left_eq box27919_1_gram51_right_eq box27919_1_gram52_checked box27919_1_gram55_checked

def box27919_1_gram43 : Tree 12 := .split 2 0x43755471 3 7 (38411486819982) box27919_1_gram44 box27919_1_gram51
private theorem box27919_1_gram43_checked : box27919_1_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box27919_1_gram43_run box27919_1_gram43_left_eq box27919_1_gram43_right_eq box27919_1_gram44_checked box27919_1_gram51_checked

def box27919_1_gram29 : Tree 12 := .split 1 0x9783 1 7 (-85872992000668) box27919_1_gram30 box27919_1_gram43
theorem box27919_1_gram29_checked : box27919_1_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box27919_1_gram29_run box27919_1_gram29_left_eq box27919_1_gram29_right_eq box27919_1_gram30_checked box27919_1_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
