module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box06.Bounds

/-! # Gram checks for row 27919 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram26_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_6_gram27_run0 : Option (Grid 12) := box27919_6_gram27_run0Rows.map Grid.ofRows
private theorem box27919_6_gram27_run0_eq : (box27919_6_gram26_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_6_gram27_run0 := by decide +kernel

private theorem box27919_6_gram27_run : box27919_6_gram26_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_6_gram27_run0 :=
  box27919_6_gram27_run0_eq

private def box27919_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram27_run0 0 0 1 7 (-89930292986378) false).map Grid.toRows)
private def box27919_6_gram27_left : Option (Grid 12) := box27919_6_gram27_leftRows.map Grid.ofRows
private theorem box27919_6_gram27_left_eq : splitChild? row27919Orientation.signs box27919_6_gram27_run0 0 0 1 7 (-89930292986378) false = box27919_6_gram27_left := by decide +kernel

private def box27919_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram27_run0 0 0 1 7 (-89930292986378) true).map Grid.toRows)
private def box27919_6_gram27_right : Option (Grid 12) := box27919_6_gram27_rightRows.map Grid.ofRows
private theorem box27919_6_gram27_right_eq : splitChild? row27919Orientation.signs box27919_6_gram27_run0 0 0 1 7 (-89930292986378) true = box27919_6_gram27_right := by decide +kernel

private def box27919_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram27_left.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_6_gram28_run0 : Option (Grid 12) := box27919_6_gram28_run0Rows.map Grid.ofRows
private theorem box27919_6_gram28_run0_eq : (box27919_6_gram27_left.bind (run row27919Orientation.signs 1 0x5471)) = box27919_6_gram28_run0 := by decide +kernel

private theorem box27919_6_gram28_run : box27919_6_gram27_left.bind (run row27919Orientation.signs 1 0x5471) = box27919_6_gram28_run0 :=
  box27919_6_gram28_run0_eq

private def box27919_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram28_run0 0 0 3 7 (43352836386111) false).map Grid.toRows)
private def box27919_6_gram28_left : Option (Grid 12) := box27919_6_gram28_leftRows.map Grid.ofRows
private theorem box27919_6_gram28_left_eq : splitChild? row27919Orientation.signs box27919_6_gram28_run0 0 0 3 7 (43352836386111) false = box27919_6_gram28_left := by decide +kernel

private def box27919_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram28_run0 0 0 3 7 (43352836386111) true).map Grid.toRows)
private def box27919_6_gram28_right : Option (Grid 12) := box27919_6_gram28_rightRows.map Grid.ofRows
private theorem box27919_6_gram28_right_eq : splitChild? row27919Orientation.signs box27919_6_gram28_run0 0 0 3 7 (43352836386111) true = box27919_6_gram28_right := by decide +kernel

private def box27919_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram28_left.bind (run row27919Orientation.signs 5 0x94759753534143759783))).map Grid.toRows)
private def box27919_6_gram29_run0 : Option (Grid 12) := box27919_6_gram29_run0Rows.map Grid.ofRows
private theorem box27919_6_gram29_run0_eq : (box27919_6_gram28_left.bind (run row27919Orientation.signs 5 0x94759753534143759783)) = box27919_6_gram29_run0 := by decide +kernel

private theorem box27919_6_gram29_run : box27919_6_gram28_left.bind (run row27919Orientation.signs 5 0x94759753534143759783) = box27919_6_gram29_run0 :=
  box27919_6_gram29_run0_eq

private def box27919_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram29_run0 0 0 1 7 (-101574657136445) false).map Grid.toRows)
private def box27919_6_gram29_left : Option (Grid 12) := box27919_6_gram29_leftRows.map Grid.ofRows
private theorem box27919_6_gram29_left_eq : splitChild? row27919Orientation.signs box27919_6_gram29_run0 0 0 1 7 (-101574657136445) false = box27919_6_gram29_left := by decide +kernel

private def box27919_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram29_run0 0 0 1 7 (-101574657136445) true).map Grid.toRows)
private def box27919_6_gram29_right : Option (Grid 12) := box27919_6_gram29_rightRows.map Grid.ofRows
private theorem box27919_6_gram29_right_eq : splitChild? row27919Orientation.signs box27919_6_gram29_run0 0 0 1 7 (-101574657136445) true = box27919_6_gram29_right := by decide +kernel

private def box27919_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram29_left.bind (run row27919Orientation.signs 32 0x32a5a395a593a352a532a590a395a5745273a072a731a03132a5a395a574a174a253a791a395a574a174a791a394a1945273917397539453905353415041403150213270547143717031))).map Grid.toRows)
private def box27919_6_gram30_run0 : Option (Grid 12) := box27919_6_gram30_run0Rows.map Grid.ofRows
private theorem box27919_6_gram30_run0_eq : (box27919_6_gram29_left.bind (run row27919Orientation.signs 32 0x32a5a395a593a352a532a590a395a5745273a072a731a03132a5a395a574a174a253a791a395a574a174a791a394a1945273917397539453905353415041403150213270547143717031)) = box27919_6_gram30_run0 := by decide +kernel

private def box27919_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram30_run0.bind (run row27919Orientation.signs 5 0x32a5a395a593a352a532))).map Grid.toRows)
private def box27919_6_gram30_run32 : Option (Grid 12) := box27919_6_gram30_run32Rows.map Grid.ofRows
private theorem box27919_6_gram30_run32_eq : (box27919_6_gram30_run0.bind (run row27919Orientation.signs 5 0x32a5a395a593a352a532)) = box27919_6_gram30_run32 := by decide +kernel

private theorem box27919_6_gram30_run : box27919_6_gram29_left.bind (run row27919Orientation.signs 37 0x32a5a395a593a352a532a590a395a5745273a072a731a03132a5a395a574a174a253a791a395a574a174a791a394a1945273917397539453905353415041403150213270547143717031) = box27919_6_gram30_run32 :=
  run_from_eq row27919Orientation.signs 32 5 0x32a5a395a593a352a532a590a395a5745273a072a731a03132a5a395a574a174a253a791a395a574a174a791a394a1945273917397539453905353415041403150213270547143717031 box27919_6_gram30_run0_eq (box27919_6_gram30_run32_eq)

def box27919_6_gram30 : Tree 12 := .close 37 0x32a5a395a593a352a532a590a395a5745273a072a731a03132a5a395a574a174a253a791a395a574a174a791a394a1945273917397539453905353415041403150213270547143717031
private theorem box27919_6_gram30_checked : box27919_6_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram30_run (by decide +kernel)

private def box27919_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram29_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_6_gram31_run0 : Option (Grid 12) := box27919_6_gram31_run0Rows.map Grid.ofRows
private theorem box27919_6_gram31_run0_eq : (box27919_6_gram29_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_6_gram31_run0 := by decide +kernel

private theorem box27919_6_gram31_run : box27919_6_gram29_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_6_gram31_run0 :=
  box27919_6_gram31_run0_eq

private def box27919_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram31_run0 0 0 3 7 (31708472236044) false).map Grid.toRows)
private def box27919_6_gram31_left : Option (Grid 12) := box27919_6_gram31_leftRows.map Grid.ofRows
private theorem box27919_6_gram31_left_eq : splitChild? row27919Orientation.signs box27919_6_gram31_run0 0 0 3 7 (31708472236044) false = box27919_6_gram31_left := by decide +kernel

private def box27919_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram31_run0 0 0 3 7 (31708472236044) true).map Grid.toRows)
private def box27919_6_gram31_right : Option (Grid 12) := box27919_6_gram31_rightRows.map Grid.ofRows
private theorem box27919_6_gram31_right_eq : splitChild? row27919Orientation.signs box27919_6_gram31_run0 0 0 3 7 (31708472236044) true = box27919_6_gram31_right := by decide +kernel

private def box27919_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram31_left.bind (run row27919Orientation.signs 20 0x52a992a5a295a574a27452739253a7913270425092b6b286a1948273917350739753945343717031))).map Grid.toRows)
private def box27919_6_gram32_run0 : Option (Grid 12) := box27919_6_gram32_run0Rows.map Grid.ofRows
private theorem box27919_6_gram32_run0_eq : (box27919_6_gram31_left.bind (run row27919Orientation.signs 20 0x52a992a5a295a574a27452739253a7913270425092b6b286a1948273917350739753945343717031)) = box27919_6_gram32_run0 := by decide +kernel

private theorem box27919_6_gram32_run : box27919_6_gram31_left.bind (run row27919Orientation.signs 20 0x52a992a5a295a574a27452739253a7913270425092b6b286a1948273917350739753945343717031) = box27919_6_gram32_run0 :=
  box27919_6_gram32_run0_eq

def box27919_6_gram32 : Tree 12 := .close 20 0x52a992a5a295a574a27452739253a7913270425092b6b286a1948273917350739753945343717031
private theorem box27919_6_gram32_checked : box27919_6_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram32_run (by decide +kernel)

private def box27919_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram31_right.bind (run row27919Orientation.signs 21 0xa742a73232714251a731a231213032a5a395a574a1745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_6_gram33_run0 : Option (Grid 12) := box27919_6_gram33_run0Rows.map Grid.ofRows
private theorem box27919_6_gram33_run0_eq : (box27919_6_gram31_right.bind (run row27919Orientation.signs 21 0xa742a73232714251a731a231213032a5a395a574a1745273a79153413270a19491739753945343717031)) = box27919_6_gram33_run0 := by decide +kernel

private theorem box27919_6_gram33_run : box27919_6_gram31_right.bind (run row27919Orientation.signs 21 0xa742a73232714251a731a231213032a5a395a574a1745273a79153413270a19491739753945343717031) = box27919_6_gram33_run0 :=
  box27919_6_gram33_run0_eq

def box27919_6_gram33 : Tree 12 := .close 21 0xa742a73232714251a731a231213032a5a395a574a1745273a79153413270a19491739753945343717031
private theorem box27919_6_gram33_checked : box27919_6_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram33_run (by decide +kernel)

def box27919_6_gram31 : Tree 12 := .split 3 0x534154714371 3 7 (31708472236044) box27919_6_gram32 box27919_6_gram33
private theorem box27919_6_gram31_checked : box27919_6_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram31_run box27919_6_gram31_left_eq box27919_6_gram31_right_eq box27919_6_gram32_checked box27919_6_gram33_checked

def box27919_6_gram29 : Tree 12 := .split 5 0x94759753534143759783 1 7 (-101574657136445) box27919_6_gram30 box27919_6_gram31
private theorem box27919_6_gram29_checked : box27919_6_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram29_run box27919_6_gram29_left_eq box27919_6_gram29_right_eq box27919_6_gram30_checked box27919_6_gram31_checked

private def box27919_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram28_right.bind (run row27919Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27919_6_gram34_run0 : Option (Grid 12) := box27919_6_gram34_run0Rows.map Grid.ofRows
private theorem box27919_6_gram34_run0_eq : (box27919_6_gram28_right.bind (run row27919Orientation.signs 1 0x4375)) = box27919_6_gram34_run0 := by decide +kernel

private theorem box27919_6_gram34_run : box27919_6_gram28_right.bind (run row27919Orientation.signs 1 0x4375) = box27919_6_gram34_run0 :=
  box27919_6_gram34_run0_eq

private def box27919_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram34_run0 0 0 1 7 (-101574657136445) false).map Grid.toRows)
private def box27919_6_gram34_left : Option (Grid 12) := box27919_6_gram34_leftRows.map Grid.ofRows
private theorem box27919_6_gram34_left_eq : splitChild? row27919Orientation.signs box27919_6_gram34_run0 0 0 1 7 (-101574657136445) false = box27919_6_gram34_left := by decide +kernel

private def box27919_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram34_run0 0 0 1 7 (-101574657136445) true).map Grid.toRows)
private def box27919_6_gram34_right : Option (Grid 12) := box27919_6_gram34_rightRows.map Grid.ofRows
private theorem box27919_6_gram34_right_eq : splitChild? row27919Orientation.signs box27919_6_gram34_run0 0 0 1 7 (-101574657136445) true = box27919_6_gram34_right := by decide +kernel

private def box27919_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram34_left.bind (run row27919Orientation.signs 10 0x8541534121303210217354714371827132713210))).map Grid.toRows)
private def box27919_6_gram35_run0 : Option (Grid 12) := box27919_6_gram35_run0Rows.map Grid.ofRows
private theorem box27919_6_gram35_run0_eq : (box27919_6_gram34_left.bind (run row27919Orientation.signs 10 0x8541534121303210217354714371827132713210)) = box27919_6_gram35_run0 := by decide +kernel

private theorem box27919_6_gram35_run : box27919_6_gram34_left.bind (run row27919Orientation.signs 10 0x8541534121303210217354714371827132713210) = box27919_6_gram35_run0 :=
  box27919_6_gram35_run0_eq

private def box27919_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram35_run0 0 0 3 7 (54997200536177) false).map Grid.toRows)
private def box27919_6_gram35_left : Option (Grid 12) := box27919_6_gram35_leftRows.map Grid.ofRows
private theorem box27919_6_gram35_left_eq : splitChild? row27919Orientation.signs box27919_6_gram35_run0 0 0 3 7 (54997200536177) false = box27919_6_gram35_left := by decide +kernel

private def box27919_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram35_run0 0 0 3 7 (54997200536177) true).map Grid.toRows)
private def box27919_6_gram35_right : Option (Grid 12) := box27919_6_gram35_rightRows.map Grid.ofRows
private theorem box27919_6_gram35_right_eq : splitChild? row27919Orientation.signs box27919_6_gram35_run0 0 0 3 7 (54997200536177) true = box27919_6_gram35_right := by decide +kernel

private def box27919_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram35_left.bind (run row27919Orientation.signs 32 0x95a2a592a532a590528792a5a39590839873857350739753a2539253a543a062a35260525341a0315287a395a2954375a574a274a174827352735073985392534253a791534132705287a19485738273917380739753945343717031))).map Grid.toRows)
private def box27919_6_gram36_run0 : Option (Grid 12) := box27919_6_gram36_run0Rows.map Grid.ofRows
private theorem box27919_6_gram36_run0_eq : (box27919_6_gram35_left.bind (run row27919Orientation.signs 32 0x95a2a592a532a590528792a5a39590839873857350739753a2539253a543a062a35260525341a0315287a395a2954375a574a274a174827352735073985392534253a791534132705287a19485738273917380739753945343717031)) = box27919_6_gram36_run0 := by decide +kernel

private def box27919_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram36_run0.bind (run row27919Orientation.signs 14 0x95a2a592a532a590528792a5a39590839873857350739753a2539253))).map Grid.toRows)
private def box27919_6_gram36_run32 : Option (Grid 12) := box27919_6_gram36_run32Rows.map Grid.ofRows
private theorem box27919_6_gram36_run32_eq : (box27919_6_gram36_run0.bind (run row27919Orientation.signs 14 0x95a2a592a532a590528792a5a39590839873857350739753a2539253)) = box27919_6_gram36_run32 := by decide +kernel

private theorem box27919_6_gram36_run : box27919_6_gram35_left.bind (run row27919Orientation.signs 46 0x95a2a592a532a590528792a5a39590839873857350739753a2539253a543a062a35260525341a0315287a395a2954375a574a274a174827352735073985392534253a791534132705287a19485738273917380739753945343717031) = box27919_6_gram36_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x95a2a592a532a590528792a5a39590839873857350739753a2539253a543a062a35260525341a0315287a395a2954375a574a274a174827352735073985392534253a791534132705287a19485738273917380739753945343717031 box27919_6_gram36_run0_eq (box27919_6_gram36_run32_eq)

def box27919_6_gram36 : Tree 12 := .close 46 0x95a2a592a532a590528792a5a39590839873857350739753a2539253a543a062a35260525341a0315287a395a2954375a574a274a174827352735073985392534253a791534132705287a19485738273917380739753945343717031
private theorem box27919_6_gram36_checked : box27919_6_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram36_run (by decide +kernel)

private def box27919_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram35_right.bind (run row27919Orientation.signs 32 0x32a5a395a593a352a532a59032105287a3958273a253a053a543a062a0315021213032105287a395a29560848273a2539253a5438471a5414031213032105287a394a194857382739173817390738073507397539453437132717031))).map Grid.toRows)
private def box27919_6_gram37_run0 : Option (Grid 12) := box27919_6_gram37_run0Rows.map Grid.ofRows
private theorem box27919_6_gram37_run0_eq : (box27919_6_gram35_right.bind (run row27919Orientation.signs 32 0x32a5a395a593a352a532a59032105287a3958273a253a053a543a062a0315021213032105287a395a29560848273a2539253a5438471a5414031213032105287a394a194857382739173817390738073507397539453437132717031)) = box27919_6_gram37_run0 := by decide +kernel

private def box27919_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram37_run0.bind (run row27919Orientation.signs 14 0x32a5a395a593a352a532a59032105287a3958273a253a053a543a062))).map Grid.toRows)
private def box27919_6_gram37_run32 : Option (Grid 12) := box27919_6_gram37_run32Rows.map Grid.ofRows
private theorem box27919_6_gram37_run32_eq : (box27919_6_gram37_run0.bind (run row27919Orientation.signs 14 0x32a5a395a593a352a532a59032105287a3958273a253a053a543a062)) = box27919_6_gram37_run32 := by decide +kernel

private theorem box27919_6_gram37_run : box27919_6_gram35_right.bind (run row27919Orientation.signs 46 0x32a5a395a593a352a532a59032105287a3958273a253a053a543a062a0315021213032105287a395a29560848273a2539253a5438471a5414031213032105287a394a194857382739173817390738073507397539453437132717031) = box27919_6_gram37_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x32a5a395a593a352a532a59032105287a3958273a253a053a543a062a0315021213032105287a395a29560848273a2539253a5438471a5414031213032105287a394a194857382739173817390738073507397539453437132717031 box27919_6_gram37_run0_eq (box27919_6_gram37_run32_eq)

def box27919_6_gram37 : Tree 12 := .close 46 0x32a5a395a593a352a532a59032105287a3958273a253a053a543a062a0315021213032105287a395a29560848273a2539253a5438471a5414031213032105287a394a194857382739173817390738073507397539453437132717031
private theorem box27919_6_gram37_checked : box27919_6_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram37_run (by decide +kernel)

def box27919_6_gram35 : Tree 12 := .split 10 0x8541534121303210217354714371827132713210 3 7 (54997200536177) box27919_6_gram36 box27919_6_gram37
private theorem box27919_6_gram35_checked : box27919_6_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram35_run box27919_6_gram35_left_eq box27919_6_gram35_right_eq box27919_6_gram36_checked box27919_6_gram37_checked

private def box27919_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram34_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_6_gram38_run0 : Option (Grid 12) := box27919_6_gram38_run0Rows.map Grid.ofRows
private theorem box27919_6_gram38_run0_eq : (box27919_6_gram34_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_6_gram38_run0 := by decide +kernel

private theorem box27919_6_gram38_run : box27919_6_gram34_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_6_gram38_run0 :=
  box27919_6_gram38_run0_eq

private def box27919_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram38_run0 0 0 3 7 (54997200536177) false).map Grid.toRows)
private def box27919_6_gram38_left : Option (Grid 12) := box27919_6_gram38_leftRows.map Grid.ofRows
private theorem box27919_6_gram38_left_eq : splitChild? row27919Orientation.signs box27919_6_gram38_run0 0 0 3 7 (54997200536177) false = box27919_6_gram38_left := by decide +kernel

private def box27919_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram38_run0 0 0 3 7 (54997200536177) true).map Grid.toRows)
private def box27919_6_gram38_right : Option (Grid 12) := box27919_6_gram38_rightRows.map Grid.ofRows
private theorem box27919_6_gram38_right_eq : splitChild? row27919Orientation.signs box27919_6_gram38_run0 0 0 3 7 (54997200536177) true = box27919_6_gram38_right := by decide +kernel

private def box27919_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram38_left.bind (run row27919Orientation.signs 18 0xa593a352a532a231213032a5a395a574a1745273a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_6_gram39_run0 : Option (Grid 12) := box27919_6_gram39_run0Rows.map Grid.ofRows
private theorem box27919_6_gram39_run0_eq : (box27919_6_gram38_left.bind (run row27919Orientation.signs 18 0xa593a352a532a231213032a5a395a574a1745273a7913270a19491739753945343717031)) = box27919_6_gram39_run0 := by decide +kernel

private theorem box27919_6_gram39_run : box27919_6_gram38_left.bind (run row27919Orientation.signs 18 0xa593a352a532a231213032a5a395a574a1745273a7913270a19491739753945343717031) = box27919_6_gram39_run0 :=
  box27919_6_gram39_run0_eq

def box27919_6_gram39 : Tree 12 := .close 18 0xa593a352a532a231213032a5a395a574a1745273a7913270a19491739753945343717031
private theorem box27919_6_gram39_checked : box27919_6_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram39_run (by decide +kernel)

private def box27919_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram38_right.bind (run row27919Orientation.signs 28 0xa5323271213052a992a532a5a395a593a2539253a543a352a395a574a791a17452739753a79153413270a194917397539453437132717031))).map Grid.toRows)
private def box27919_6_gram40_run0 : Option (Grid 12) := box27919_6_gram40_run0Rows.map Grid.ofRows
private theorem box27919_6_gram40_run0_eq : (box27919_6_gram38_right.bind (run row27919Orientation.signs 28 0xa5323271213052a992a532a5a395a593a2539253a543a352a395a574a791a17452739753a79153413270a194917397539453437132717031)) = box27919_6_gram40_run0 := by decide +kernel

private theorem box27919_6_gram40_run : box27919_6_gram38_right.bind (run row27919Orientation.signs 28 0xa5323271213052a992a532a5a395a593a2539253a543a352a395a574a791a17452739753a79153413270a194917397539453437132717031) = box27919_6_gram40_run0 :=
  box27919_6_gram40_run0_eq

def box27919_6_gram40 : Tree 12 := .close 28 0xa5323271213052a992a532a5a395a593a2539253a543a352a395a574a791a17452739753a79153413270a194917397539453437132717031
private theorem box27919_6_gram40_checked : box27919_6_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram40_run (by decide +kernel)

def box27919_6_gram38 : Tree 12 := .split 3 0x534154714371 3 7 (54997200536177) box27919_6_gram39 box27919_6_gram40
private theorem box27919_6_gram38_checked : box27919_6_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram38_run box27919_6_gram38_left_eq box27919_6_gram38_right_eq box27919_6_gram39_checked box27919_6_gram40_checked

def box27919_6_gram34 : Tree 12 := .split 1 0x4375 1 7 (-101574657136445) box27919_6_gram35 box27919_6_gram38
private theorem box27919_6_gram34_checked : box27919_6_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram34_run box27919_6_gram34_left_eq box27919_6_gram34_right_eq box27919_6_gram35_checked box27919_6_gram38_checked

def box27919_6_gram28 : Tree 12 := .split 1 0x5471 3 7 (43352836386111) box27919_6_gram29 box27919_6_gram34
private theorem box27919_6_gram28_checked : box27919_6_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram28_run box27919_6_gram28_left_eq box27919_6_gram28_right_eq box27919_6_gram29_checked box27919_6_gram34_checked

private def box27919_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram27_right.bind (run row27919Orientation.signs 3 0x854143755471))).map Grid.toRows)
private def box27919_6_gram41_run0 : Option (Grid 12) := box27919_6_gram41_run0Rows.map Grid.ofRows
private theorem box27919_6_gram41_run0_eq : (box27919_6_gram27_right.bind (run row27919Orientation.signs 3 0x854143755471)) = box27919_6_gram41_run0 := by decide +kernel

private theorem box27919_6_gram41_run : box27919_6_gram27_right.bind (run row27919Orientation.signs 3 0x854143755471) = box27919_6_gram41_run0 :=
  box27919_6_gram41_run0_eq

private def box27919_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram41_run0 0 0 3 7 (43352836386111) false).map Grid.toRows)
private def box27919_6_gram41_left : Option (Grid 12) := box27919_6_gram41_leftRows.map Grid.ofRows
private theorem box27919_6_gram41_left_eq : splitChild? row27919Orientation.signs box27919_6_gram41_run0 0 0 3 7 (43352836386111) false = box27919_6_gram41_left := by decide +kernel

private def box27919_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram41_run0 0 0 3 7 (43352836386111) true).map Grid.toRows)
private def box27919_6_gram41_right : Option (Grid 12) := box27919_6_gram41_rightRows.map Grid.ofRows
private theorem box27919_6_gram41_right_eq : splitChild? row27919Orientation.signs box27919_6_gram41_run0 0 0 3 7 (43352836386111) true = box27919_6_gram41_right := by decide +kernel

private theorem box27919_6_gram42_run : box27919_6_gram41_left.bind (run row27919Orientation.signs 0 0x0) = box27919_6_gram41_left :=
  run_from_zero row27919Orientation.signs 0 box27919_6_gram41_left

private def box27919_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram41_left 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27919_6_gram42_left : Option (Grid 12) := box27919_6_gram42_leftRows.map Grid.ofRows
private theorem box27919_6_gram42_left_eq : splitChild? row27919Orientation.signs box27919_6_gram41_left 0 0 1 7 (-78285928836312) false = box27919_6_gram42_left := by decide +kernel

private def box27919_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram41_left 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27919_6_gram42_right : Option (Grid 12) := box27919_6_gram42_rightRows.map Grid.ofRows
private theorem box27919_6_gram42_right_eq : splitChild? row27919Orientation.signs box27919_6_gram41_left 0 0 1 7 (-78285928836312) true = box27919_6_gram42_right := by decide +kernel

private def box27919_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram42_left.bind (run row27919Orientation.signs 4 0x8571547150717031))).map Grid.toRows)
private def box27919_6_gram43_run0 : Option (Grid 12) := box27919_6_gram43_run0Rows.map Grid.ofRows
private theorem box27919_6_gram43_run0_eq : (box27919_6_gram42_left.bind (run row27919Orientation.signs 4 0x8571547150717031)) = box27919_6_gram43_run0 := by decide +kernel

private theorem box27919_6_gram43_run : box27919_6_gram42_left.bind (run row27919Orientation.signs 4 0x8571547150717031) = box27919_6_gram43_run0 :=
  box27919_6_gram43_run0_eq

private def box27919_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram43_run0 0 0 3 7 (31708472236044) false).map Grid.toRows)
private def box27919_6_gram43_left : Option (Grid 12) := box27919_6_gram43_leftRows.map Grid.ofRows
private theorem box27919_6_gram43_left_eq : splitChild? row27919Orientation.signs box27919_6_gram43_run0 0 0 3 7 (31708472236044) false = box27919_6_gram43_left := by decide +kernel

private def box27919_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram43_run0 0 0 3 7 (31708472236044) true).map Grid.toRows)
private def box27919_6_gram43_right : Option (Grid 12) := box27919_6_gram43_rightRows.map Grid.ofRows
private theorem box27919_6_gram43_right_eq : splitChild? row27919Orientation.signs box27919_6_gram43_run0 0 0 3 7 (31708472236044) true = box27919_6_gram43_right := by decide +kernel

private def box27919_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram43_left.bind (run row27919Orientation.signs 26 0xa592a53292a532a5a395a295a574a274a79192b6a19494504250b283827352739173975392539053534150414031327043717031))).map Grid.toRows)
private def box27919_6_gram44_run0 : Option (Grid 12) := box27919_6_gram44_run0Rows.map Grid.ofRows
private theorem box27919_6_gram44_run0_eq : (box27919_6_gram43_left.bind (run row27919Orientation.signs 26 0xa592a53292a532a5a395a295a574a274a79192b6a19494504250b283827352739173975392539053534150414031327043717031)) = box27919_6_gram44_run0 := by decide +kernel

private theorem box27919_6_gram44_run : box27919_6_gram43_left.bind (run row27919Orientation.signs 26 0xa592a53292a532a5a395a295a574a274a79192b6a19494504250b283827352739173975392539053534150414031327043717031) = box27919_6_gram44_run0 :=
  box27919_6_gram44_run0_eq

def box27919_6_gram44 : Tree 12 := .close 26 0xa592a53292a532a5a395a295a574a274a79192b6a19494504250b283827352739173975392539053534150414031327043717031
private theorem box27919_6_gram44_checked : box27919_6_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram44_run (by decide +kernel)

private def box27919_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram43_right.bind (run row27919Orientation.signs 4 0x5341945043717031))).map Grid.toRows)
private def box27919_6_gram45_run0 : Option (Grid 12) := box27919_6_gram45_run0Rows.map Grid.ofRows
private theorem box27919_6_gram45_run0_eq : (box27919_6_gram43_right.bind (run row27919Orientation.signs 4 0x5341945043717031)) = box27919_6_gram45_run0 := by decide +kernel

private theorem box27919_6_gram45_run : box27919_6_gram43_right.bind (run row27919Orientation.signs 4 0x5341945043717031) = box27919_6_gram45_run0 :=
  box27919_6_gram45_run0_eq

private def box27919_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram45_run0 0 0 3 7 (37530654311077) false).map Grid.toRows)
private def box27919_6_gram45_left : Option (Grid 12) := box27919_6_gram45_leftRows.map Grid.ofRows
private theorem box27919_6_gram45_left_eq : splitChild? row27919Orientation.signs box27919_6_gram45_run0 0 0 3 7 (37530654311077) false = box27919_6_gram45_left := by decide +kernel

private def box27919_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram45_run0 0 0 3 7 (37530654311077) true).map Grid.toRows)
private def box27919_6_gram45_right : Option (Grid 12) := box27919_6_gram45_rightRows.map Grid.ofRows
private theorem box27919_6_gram45_right_eq : splitChild? row27919Orientation.signs box27919_6_gram45_run0 0 0 3 7 (37530654311077) true = box27919_6_gram45_right := by decide +kernel

private def box27919_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram45_left.bind (run row27919Orientation.signs 20 0x52a9a295a574a2749253a7914231327092b6a194b283827352739173217397539453437170313270))).map Grid.toRows)
private def box27919_6_gram46_run0 : Option (Grid 12) := box27919_6_gram46_run0Rows.map Grid.ofRows
private theorem box27919_6_gram46_run0_eq : (box27919_6_gram45_left.bind (run row27919Orientation.signs 20 0x52a9a295a574a2749253a7914231327092b6a194b283827352739173217397539453437170313270)) = box27919_6_gram46_run0 := by decide +kernel

private theorem box27919_6_gram46_run : box27919_6_gram45_left.bind (run row27919Orientation.signs 20 0x52a9a295a574a2749253a7914231327092b6a194b283827352739173217397539453437170313270) = box27919_6_gram46_run0 :=
  box27919_6_gram46_run0_eq

def box27919_6_gram46 : Tree 12 := .close 20 0x52a9a295a574a2749253a7914231327092b6a194b283827352739173217397539453437170313270
private theorem box27919_6_gram46_checked : box27919_6_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram46_run (by decide +kernel)

private def box27919_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram45_right.bind (run row27919Orientation.signs 32 0xa752a732a532a791a291213052a992a532a5a395a295a574a274a17452739253a79153414231327092b6b285a19485738273527391732173975394535371437170313270))).map Grid.toRows)
private def box27919_6_gram47_run0 : Option (Grid 12) := box27919_6_gram47_run0Rows.map Grid.ofRows
private theorem box27919_6_gram47_run0_eq : (box27919_6_gram45_right.bind (run row27919Orientation.signs 32 0xa752a732a532a791a291213052a992a532a5a395a295a574a274a17452739253a79153414231327092b6b285a19485738273527391732173975394535371437170313270)) = box27919_6_gram47_run0 := by decide +kernel

private def box27919_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram47_run0.bind (run row27919Orientation.signs 2 0xa752a732))).map Grid.toRows)
private def box27919_6_gram47_run32 : Option (Grid 12) := box27919_6_gram47_run32Rows.map Grid.ofRows
private theorem box27919_6_gram47_run32_eq : (box27919_6_gram47_run0.bind (run row27919Orientation.signs 2 0xa752a732)) = box27919_6_gram47_run32 := by decide +kernel

private theorem box27919_6_gram47_run : box27919_6_gram45_right.bind (run row27919Orientation.signs 34 0xa752a732a532a791a291213052a992a532a5a395a295a574a274a17452739253a79153414231327092b6b285a19485738273527391732173975394535371437170313270) = box27919_6_gram47_run32 :=
  run_from_eq row27919Orientation.signs 32 2 0xa752a732a532a791a291213052a992a532a5a395a295a574a274a17452739253a79153414231327092b6b285a19485738273527391732173975394535371437170313270 box27919_6_gram47_run0_eq (box27919_6_gram47_run32_eq)

def box27919_6_gram47 : Tree 12 := .close 34 0xa752a732a532a791a291213052a992a532a5a395a295a574a274a17452739253a79153414231327092b6b285a19485738273527391732173975394535371437170313270
private theorem box27919_6_gram47_checked : box27919_6_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram47_run (by decide +kernel)

def box27919_6_gram45 : Tree 12 := .split 4 0x5341945043717031 3 7 (37530654311077) box27919_6_gram46 box27919_6_gram47
private theorem box27919_6_gram45_checked : box27919_6_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram45_run box27919_6_gram45_left_eq box27919_6_gram45_right_eq box27919_6_gram46_checked box27919_6_gram47_checked

def box27919_6_gram43 : Tree 12 := .split 4 0x8571547150717031 3 7 (31708472236044) box27919_6_gram44 box27919_6_gram45
private theorem box27919_6_gram43_checked : box27919_6_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram43_run box27919_6_gram43_left_eq box27919_6_gram43_right_eq box27919_6_gram44_checked box27919_6_gram45_checked

private def box27919_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram42_right.bind (run row27919Orientation.signs 7 0x61523270a5745471537150717031))).map Grid.toRows)
private def box27919_6_gram48_run0 : Option (Grid 12) := box27919_6_gram48_run0Rows.map Grid.ofRows
private theorem box27919_6_gram48_run0_eq : (box27919_6_gram42_right.bind (run row27919Orientation.signs 7 0x61523270a5745471537150717031)) = box27919_6_gram48_run0 := by decide +kernel

private theorem box27919_6_gram48_run : box27919_6_gram42_right.bind (run row27919Orientation.signs 7 0x61523270a5745471537150717031) = box27919_6_gram48_run0 :=
  box27919_6_gram48_run0_eq

private def box27919_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram48_run0 0 0 3 7 (31708472236044) false).map Grid.toRows)
private def box27919_6_gram48_left : Option (Grid 12) := box27919_6_gram48_leftRows.map Grid.ofRows
private theorem box27919_6_gram48_left_eq : splitChild? row27919Orientation.signs box27919_6_gram48_run0 0 0 3 7 (31708472236044) false = box27919_6_gram48_left := by decide +kernel

private def box27919_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram48_run0 0 0 3 7 (31708472236044) true).map Grid.toRows)
private def box27919_6_gram48_right : Option (Grid 12) := box27919_6_gram48_rightRows.map Grid.ofRows
private theorem box27919_6_gram48_right_eq : splitChild? row27919Orientation.signs box27919_6_gram48_run0 0 0 3 7 (31708472236044) true = box27919_6_gram48_right := by decide +kernel

private def box27919_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram48_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a764a793a592a3529732763264813250639792a6a276967361739253a562763263976387657352737632639796737632325063b9b3876387b785857352739753b352b781968185715341504140313270618498738473527391738173975343717031))).map Grid.toRows)
private def box27919_6_gram49_run0 : Option (Grid 12) := box27919_6_gram49_run0Rows.map Grid.ofRows
private theorem box27919_6_gram49_run0_eq : (box27919_6_gram48_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a764a793a592a3529732763264813250639792a6a276967361739253a562763263976387657352737632639796737632325063b9b3876387b785857352739753b352b781968185715341504140313270618498738473527391738173975343717031)) = box27919_6_gram49_run0 := by decide +kernel

private def box27919_6_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram49_run0.bind (run row27919Orientation.signs 20 0x32a5a395a574a764a793a592a3529732763264813250639792a6a276967361739253a56276326397))).map Grid.toRows)
private def box27919_6_gram49_run32 : Option (Grid 12) := box27919_6_gram49_run32Rows.map Grid.ofRows
private theorem box27919_6_gram49_run32_eq : (box27919_6_gram49_run0.bind (run row27919Orientation.signs 20 0x32a5a395a574a764a793a592a3529732763264813250639792a6a276967361739253a56276326397)) = box27919_6_gram49_run32 := by decide +kernel

private theorem box27919_6_gram49_run : box27919_6_gram48_left.bind (run row27919Orientation.signs 52 0x32a5a395a574a764a793a592a3529732763264813250639792a6a276967361739253a562763263976387657352737632639796737632325063b9b3876387b785857352739753b352b781968185715341504140313270618498738473527391738173975343717031) = box27919_6_gram49_run32 :=
  run_from_eq row27919Orientation.signs 32 20 0x32a5a395a574a764a793a592a3529732763264813250639792a6a276967361739253a562763263976387657352737632639796737632325063b9b3876387b785857352739753b352b781968185715341504140313270618498738473527391738173975343717031 box27919_6_gram49_run0_eq (box27919_6_gram49_run32_eq)

def box27919_6_gram49 : Tree 12 := .close 52 0x32a5a395a574a764a793a592a3529732763264813250639792a6a276967361739253a562763263976387657352737632639796737632325063b9b3876387b785857352739753b352b781968185715341504140313270618498738473527391738173975343717031
private theorem box27919_6_gram49_checked : box27919_6_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram48_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram49_run (by decide +kernel)

private def box27919_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram48_right.bind (run row27919Orientation.signs 11 0x945092b6b28682739053534150414031327043717031))).map Grid.toRows)
private def box27919_6_gram50_run0 : Option (Grid 12) := box27919_6_gram50_run0Rows.map Grid.ofRows
private theorem box27919_6_gram50_run0_eq : (box27919_6_gram48_right.bind (run row27919Orientation.signs 11 0x945092b6b28682739053534150414031327043717031)) = box27919_6_gram50_run0 := by decide +kernel

private theorem box27919_6_gram50_run : box27919_6_gram48_right.bind (run row27919Orientation.signs 11 0x945092b6b28682739053534150414031327043717031) = box27919_6_gram50_run0 :=
  box27919_6_gram50_run0_eq

private def box27919_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram50_run0 0 0 1 7 (-72463746761279) false).map Grid.toRows)
private def box27919_6_gram50_left : Option (Grid 12) := box27919_6_gram50_leftRows.map Grid.ofRows
private theorem box27919_6_gram50_left_eq : splitChild? row27919Orientation.signs box27919_6_gram50_run0 0 0 1 7 (-72463746761279) false = box27919_6_gram50_left := by decide +kernel

private def box27919_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram50_run0 0 0 1 7 (-72463746761279) true).map Grid.toRows)
private def box27919_6_gram50_right : Option (Grid 12) := box27919_6_gram50_rightRows.map Grid.ofRows
private theorem box27919_6_gram50_right_eq : splitChild? row27919Orientation.signs box27919_6_gram50_run0 0 0 1 7 (-72463746761279) true = box27919_6_gram50_right := by decide +kernel

private def box27919_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram50_left.bind (run row27919Orientation.signs 23 0x432042a992a532a5a395a295a574a2749253a791534142313270a194527391732173975394535471537143717031))).map Grid.toRows)
private def box27919_6_gram51_run0 : Option (Grid 12) := box27919_6_gram51_run0Rows.map Grid.ofRows
private theorem box27919_6_gram51_run0_eq : (box27919_6_gram50_left.bind (run row27919Orientation.signs 23 0x432042a992a532a5a395a295a574a2749253a791534142313270a194527391732173975394535471537143717031)) = box27919_6_gram51_run0 := by decide +kernel

private theorem box27919_6_gram51_run : box27919_6_gram50_left.bind (run row27919Orientation.signs 23 0x432042a992a532a5a395a295a574a2749253a791534142313270a194527391732173975394535471537143717031) = box27919_6_gram51_run0 :=
  box27919_6_gram51_run0_eq

def box27919_6_gram51 : Tree 12 := .close 23 0x432042a992a532a5a395a295a574a2749253a791534142313270a194527391732173975394535471537143717031
private theorem box27919_6_gram51_checked : box27919_6_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram50_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram51_run (by decide +kernel)

private def box27919_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram50_right.bind (run row27919Orientation.signs 28 0x21a3a193917321739753a143a352a2313250213032a5a395a574a17452732173a7915341504140313270a194917397535471537143717031))).map Grid.toRows)
private def box27919_6_gram52_run0 : Option (Grid 12) := box27919_6_gram52_run0Rows.map Grid.ofRows
private theorem box27919_6_gram52_run0_eq : (box27919_6_gram50_right.bind (run row27919Orientation.signs 28 0x21a3a193917321739753a143a352a2313250213032a5a395a574a17452732173a7915341504140313270a194917397535471537143717031)) = box27919_6_gram52_run0 := by decide +kernel

private theorem box27919_6_gram52_run : box27919_6_gram50_right.bind (run row27919Orientation.signs 28 0x21a3a193917321739753a143a352a2313250213032a5a395a574a17452732173a7915341504140313270a194917397535471537143717031) = box27919_6_gram52_run0 :=
  box27919_6_gram52_run0_eq

def box27919_6_gram52 : Tree 12 := .close 28 0x21a3a193917321739753a143a352a2313250213032a5a395a574a17452732173a7915341504140313270a194917397535471537143717031
private theorem box27919_6_gram52_checked : box27919_6_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram52_run (by decide +kernel)

def box27919_6_gram50 : Tree 12 := .split 11 0x945092b6b28682739053534150414031327043717031 1 7 (-72463746761279) box27919_6_gram51 box27919_6_gram52
private theorem box27919_6_gram50_checked : box27919_6_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram50_run box27919_6_gram50_left_eq box27919_6_gram50_right_eq box27919_6_gram51_checked box27919_6_gram52_checked

def box27919_6_gram48 : Tree 12 := .split 7 0x61523270a5745471537150717031 3 7 (31708472236044) box27919_6_gram49 box27919_6_gram50
private theorem box27919_6_gram48_checked : box27919_6_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram48_run box27919_6_gram48_left_eq box27919_6_gram48_right_eq box27919_6_gram49_checked box27919_6_gram50_checked

def box27919_6_gram42 : Tree 12 := .split 0 0x0 1 7 (-78285928836312) box27919_6_gram43 box27919_6_gram48
private theorem box27919_6_gram42_checked : box27919_6_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram42_run box27919_6_gram42_left_eq box27919_6_gram42_right_eq box27919_6_gram43_checked box27919_6_gram48_checked

private def box27919_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram41_right.bind (run row27919Orientation.signs 2 0x94759753))).map Grid.toRows)
private def box27919_6_gram53_run0 : Option (Grid 12) := box27919_6_gram53_run0Rows.map Grid.ofRows
private theorem box27919_6_gram53_run0_eq : (box27919_6_gram41_right.bind (run row27919Orientation.signs 2 0x94759753)) = box27919_6_gram53_run0 := by decide +kernel

private theorem box27919_6_gram53_run : box27919_6_gram41_right.bind (run row27919Orientation.signs 2 0x94759753) = box27919_6_gram53_run0 :=
  box27919_6_gram53_run0_eq

private def box27919_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram53_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27919_6_gram53_left : Option (Grid 12) := box27919_6_gram53_leftRows.map Grid.ofRows
private theorem box27919_6_gram53_left_eq : splitChild? row27919Orientation.signs box27919_6_gram53_run0 0 0 1 7 (-78285928836312) false = box27919_6_gram53_left := by decide +kernel

private def box27919_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram53_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27919_6_gram53_right : Option (Grid 12) := box27919_6_gram53_rightRows.map Grid.ofRows
private theorem box27919_6_gram53_right_eq : splitChild? row27919Orientation.signs box27919_6_gram53_run0 0 0 1 7 (-78285928836312) true = box27919_6_gram53_right := by decide +kernel

private def box27919_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram53_left.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_6_gram54_run0 : Option (Grid 12) := box27919_6_gram54_run0Rows.map Grid.ofRows
private theorem box27919_6_gram54_run0_eq : (box27919_6_gram53_left.bind (run row27919Orientation.signs 1 0x5471)) = box27919_6_gram54_run0 := by decide +kernel

private theorem box27919_6_gram54_run : box27919_6_gram53_left.bind (run row27919Orientation.signs 1 0x5471) = box27919_6_gram54_run0 :=
  box27919_6_gram54_run0_eq

private def box27919_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram54_run0 0 0 3 7 (54997200536177) false).map Grid.toRows)
private def box27919_6_gram54_left : Option (Grid 12) := box27919_6_gram54_leftRows.map Grid.ofRows
private theorem box27919_6_gram54_left_eq : splitChild? row27919Orientation.signs box27919_6_gram54_run0 0 0 3 7 (54997200536177) false = box27919_6_gram54_left := by decide +kernel

private def box27919_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram54_run0 0 0 3 7 (54997200536177) true).map Grid.toRows)
private def box27919_6_gram54_right : Option (Grid 12) := box27919_6_gram54_rightRows.map Grid.ofRows
private theorem box27919_6_gram54_right_eq : splitChild? row27919Orientation.signs box27919_6_gram54_run0 0 0 3 7 (54997200536177) true = box27919_6_gram54_right := by decide +kernel

private def box27919_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram54_left.bind (run row27919Orientation.signs 23 0x3120219792a532a5a395a295a574a793a593a253a352a5749253a791a19452739173975394535341327043717031))).map Grid.toRows)
private def box27919_6_gram55_run0 : Option (Grid 12) := box27919_6_gram55_run0Rows.map Grid.ofRows
private theorem box27919_6_gram55_run0_eq : (box27919_6_gram54_left.bind (run row27919Orientation.signs 23 0x3120219792a532a5a395a295a574a793a593a253a352a5749253a791a19452739173975394535341327043717031)) = box27919_6_gram55_run0 := by decide +kernel

private theorem box27919_6_gram55_run : box27919_6_gram54_left.bind (run row27919Orientation.signs 23 0x3120219792a532a5a395a295a574a793a593a253a352a5749253a791a19452739173975394535341327043717031) = box27919_6_gram55_run0 :=
  box27919_6_gram55_run0_eq

def box27919_6_gram55 : Tree 12 := .close 23 0x3120219792a532a5a395a295a574a793a593a253a352a5749253a791a19452739173975394535341327043717031
private theorem box27919_6_gram55_checked : box27919_6_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram55_run (by decide +kernel)

private def box27919_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram54_right.bind (run row27919Orientation.signs 2 0x53414371))).map Grid.toRows)
private def box27919_6_gram56_run0 : Option (Grid 12) := box27919_6_gram56_run0Rows.map Grid.ofRows
private theorem box27919_6_gram56_run0_eq : (box27919_6_gram54_right.bind (run row27919Orientation.signs 2 0x53414371)) = box27919_6_gram56_run0 := by decide +kernel

private theorem box27919_6_gram56_run : box27919_6_gram54_right.bind (run row27919Orientation.signs 2 0x53414371) = box27919_6_gram56_run0 :=
  box27919_6_gram56_run0_eq

private def box27919_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram56_run0 0 0 3 7 (60819382611210) false).map Grid.toRows)
private def box27919_6_gram56_left : Option (Grid 12) := box27919_6_gram56_leftRows.map Grid.ofRows
private theorem box27919_6_gram56_left_eq : splitChild? row27919Orientation.signs box27919_6_gram56_run0 0 0 3 7 (60819382611210) false = box27919_6_gram56_left := by decide +kernel

private def box27919_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram56_run0 0 0 3 7 (60819382611210) true).map Grid.toRows)
private def box27919_6_gram56_right : Option (Grid 12) := box27919_6_gram56_rightRows.map Grid.ofRows
private theorem box27919_6_gram56_right_eq : splitChild? row27919Orientation.signs box27919_6_gram56_run0 0 0 3 7 (60819382611210) true = box27919_6_gram56_right := by decide +kernel

private def box27919_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram56_left.bind (run row27919Orientation.signs 14 0x52a3a593a352a395a5745273a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_6_gram57_run0 : Option (Grid 12) := box27919_6_gram57_run0Rows.map Grid.ofRows
private theorem box27919_6_gram57_run0_eq : (box27919_6_gram56_left.bind (run row27919Orientation.signs 14 0x52a3a593a352a395a5745273a7913270a19491739753945343717031)) = box27919_6_gram57_run0 := by decide +kernel

private theorem box27919_6_gram57_run : box27919_6_gram56_left.bind (run row27919Orientation.signs 14 0x52a3a593a352a395a5745273a7913270a19491739753945343717031) = box27919_6_gram57_run0 :=
  box27919_6_gram57_run0_eq

def box27919_6_gram57 : Tree 12 := .close 14 0x52a3a593a352a395a5745273a7913270a19491739753945343717031
private theorem box27919_6_gram57_checked : box27919_6_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram57_run (by decide +kernel)

private def box27919_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram56_right.bind (run row27919Orientation.signs 20 0x32a5a395a295a574a793a593a2539253a352a5745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_6_gram58_run0 : Option (Grid 12) := box27919_6_gram58_run0Rows.map Grid.ofRows
private theorem box27919_6_gram58_run0_eq : (box27919_6_gram56_right.bind (run row27919Orientation.signs 20 0x32a5a395a295a574a793a593a2539253a352a5745273a79153413270a19491739753945343717031)) = box27919_6_gram58_run0 := by decide +kernel

private theorem box27919_6_gram58_run : box27919_6_gram56_right.bind (run row27919Orientation.signs 20 0x32a5a395a295a574a793a593a2539253a352a5745273a79153413270a19491739753945343717031) = box27919_6_gram58_run0 :=
  box27919_6_gram58_run0_eq

def box27919_6_gram58 : Tree 12 := .close 20 0x32a5a395a295a574a793a593a2539253a352a5745273a79153413270a19491739753945343717031
private theorem box27919_6_gram58_checked : box27919_6_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram58_run (by decide +kernel)

def box27919_6_gram56 : Tree 12 := .split 2 0x53414371 3 7 (60819382611210) box27919_6_gram57 box27919_6_gram58
private theorem box27919_6_gram56_checked : box27919_6_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram54_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram56_run box27919_6_gram56_left_eq box27919_6_gram56_right_eq box27919_6_gram57_checked box27919_6_gram58_checked

def box27919_6_gram54 : Tree 12 := .split 1 0x5471 3 7 (54997200536177) box27919_6_gram55 box27919_6_gram56
private theorem box27919_6_gram54_checked : box27919_6_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram53_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram54_run box27919_6_gram54_left_eq box27919_6_gram54_right_eq box27919_6_gram55_checked box27919_6_gram56_checked

private theorem box27919_6_gram59_run : box27919_6_gram53_right.bind (run row27919Orientation.signs 0 0x0) = box27919_6_gram53_right :=
  run_from_zero row27919Orientation.signs 0 box27919_6_gram53_right

private def box27919_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram53_right 0 0 3 7 (54997200536177) false).map Grid.toRows)
private def box27919_6_gram59_left : Option (Grid 12) := box27919_6_gram59_leftRows.map Grid.ofRows
private theorem box27919_6_gram59_left_eq : splitChild? row27919Orientation.signs box27919_6_gram53_right 0 0 3 7 (54997200536177) false = box27919_6_gram59_left := by decide +kernel

private def box27919_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram53_right 0 0 3 7 (54997200536177) true).map Grid.toRows)
private def box27919_6_gram59_right : Option (Grid 12) := box27919_6_gram59_rightRows.map Grid.ofRows
private theorem box27919_6_gram59_right_eq : splitChild? row27919Orientation.signs box27919_6_gram53_right 0 0 3 7 (54997200536177) true = box27919_6_gram59_right := by decide +kernel

private theorem box27919_6_gram60_run : box27919_6_gram59_left.bind (run row27919Orientation.signs 0 0x0) = box27919_6_gram59_left :=
  run_from_zero row27919Orientation.signs 0 box27919_6_gram59_left

private def box27919_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram59_left 0 0 1 7 (-72463746761279) false).map Grid.toRows)
private def box27919_6_gram60_left : Option (Grid 12) := box27919_6_gram60_leftRows.map Grid.ofRows
private theorem box27919_6_gram60_left_eq : splitChild? row27919Orientation.signs box27919_6_gram59_left 0 0 1 7 (-72463746761279) false = box27919_6_gram60_left := by decide +kernel

private def box27919_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram59_left 0 0 1 7 (-72463746761279) true).map Grid.toRows)
private def box27919_6_gram60_right : Option (Grid 12) := box27919_6_gram60_rightRows.map Grid.ofRows
private theorem box27919_6_gram60_right_eq : splitChild? row27919Orientation.signs box27919_6_gram59_left 0 0 1 7 (-72463746761279) true = box27919_6_gram60_right := by decide +kernel

private def box27919_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram60_left.bind (run row27919Orientation.signs 24 0x21a3a1932173a143a3523271a231213032a5a395a574a1745273a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_6_gram61_run0 : Option (Grid 12) := box27919_6_gram61_run0Rows.map Grid.ofRows
private theorem box27919_6_gram61_run0_eq : (box27919_6_gram60_left.bind (run row27919Orientation.signs 24 0x21a3a1932173a143a3523271a231213032a5a395a574a1745273a79153413270a1949173975394535471537143717031)) = box27919_6_gram61_run0 := by decide +kernel

private theorem box27919_6_gram61_run : box27919_6_gram60_left.bind (run row27919Orientation.signs 24 0x21a3a1932173a143a3523271a231213032a5a395a574a1745273a79153413270a1949173975394535471537143717031) = box27919_6_gram61_run0 :=
  box27919_6_gram61_run0_eq

def box27919_6_gram61 : Tree 12 := .close 24 0x21a3a1932173a143a3523271a231213032a5a395a574a1745273a79153413270a1949173975394535471537143717031
private theorem box27919_6_gram61_checked : box27919_6_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram61_run (by decide +kernel)

private def box27919_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram60_right.bind (run row27919Orientation.signs 16 0x32a5a395a574a793a352a5745273a791327091739753a1435471537143717031))).map Grid.toRows)
private def box27919_6_gram62_run0 : Option (Grid 12) := box27919_6_gram62_run0Rows.map Grid.ofRows
private theorem box27919_6_gram62_run0_eq : (box27919_6_gram60_right.bind (run row27919Orientation.signs 16 0x32a5a395a574a793a352a5745273a791327091739753a1435471537143717031)) = box27919_6_gram62_run0 := by decide +kernel

private theorem box27919_6_gram62_run : box27919_6_gram60_right.bind (run row27919Orientation.signs 16 0x32a5a395a574a793a352a5745273a791327091739753a1435471537143717031) = box27919_6_gram62_run0 :=
  box27919_6_gram62_run0_eq

def box27919_6_gram62 : Tree 12 := .close 16 0x32a5a395a574a793a352a5745273a791327091739753a1435471537143717031
private theorem box27919_6_gram62_checked : box27919_6_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram62_run (by decide +kernel)

def box27919_6_gram60 : Tree 12 := .split 0 0x0 1 7 (-72463746761279) box27919_6_gram61 box27919_6_gram62
private theorem box27919_6_gram60_checked : box27919_6_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram60_run box27919_6_gram60_left_eq box27919_6_gram60_right_eq box27919_6_gram61_checked box27919_6_gram62_checked

private def box27919_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram59_right.bind (run row27919Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27919_6_gram63_run0 : Option (Grid 12) := box27919_6_gram63_run0Rows.map Grid.ofRows
private theorem box27919_6_gram63_run0_eq : (box27919_6_gram59_right.bind (run row27919Orientation.signs 2 0x32707031)) = box27919_6_gram63_run0 := by decide +kernel

private theorem box27919_6_gram63_run : box27919_6_gram59_right.bind (run row27919Orientation.signs 2 0x32707031) = box27919_6_gram63_run0 :=
  box27919_6_gram63_run0_eq

private def box27919_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram63_run0 0 0 1 7 (-72463746761279) false).map Grid.toRows)
private def box27919_6_gram63_left : Option (Grid 12) := box27919_6_gram63_leftRows.map Grid.ofRows
private theorem box27919_6_gram63_left_eq : splitChild? row27919Orientation.signs box27919_6_gram63_run0 0 0 1 7 (-72463746761279) false = box27919_6_gram63_left := by decide +kernel

private def box27919_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram63_run0 0 0 1 7 (-72463746761279) true).map Grid.toRows)
private def box27919_6_gram63_right : Option (Grid 12) := box27919_6_gram63_rightRows.map Grid.ofRows
private theorem box27919_6_gram63_right_eq : splitChild? row27919Orientation.signs box27919_6_gram63_run0 0 0 1 7 (-72463746761279) true = box27919_6_gram63_right := by decide +kernel

private def box27919_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram63_left.bind (run row27919Orientation.signs 27 0x217552a4a574a274a754a793a593a3524270a574a27452732173a7915341423140313270a19491732173975394535471537143717031))).map Grid.toRows)
private def box27919_6_gram64_run0 : Option (Grid 12) := box27919_6_gram64_run0Rows.map Grid.ofRows
private theorem box27919_6_gram64_run0_eq : (box27919_6_gram63_left.bind (run row27919Orientation.signs 27 0x217552a4a574a274a754a793a593a3524270a574a27452732173a7915341423140313270a19491732173975394535471537143717031)) = box27919_6_gram64_run0 := by decide +kernel

private theorem box27919_6_gram64_run : box27919_6_gram63_left.bind (run row27919Orientation.signs 27 0x217552a4a574a274a754a793a593a3524270a574a27452732173a7915341423140313270a19491732173975394535471537143717031) = box27919_6_gram64_run0 :=
  box27919_6_gram64_run0_eq

def box27919_6_gram64 : Tree 12 := .close 27 0x217552a4a574a274a754a793a593a3524270a574a27452732173a7915341423140313270a19491732173975394535471537143717031
private theorem box27919_6_gram64_checked : box27919_6_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram63_left = true :=
  Tree.checkToFrom_close_eq box27919_6_gram64_run (by decide +kernel)

private def box27919_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram63_right.bind (run row27919Orientation.signs 18 0x32a5a395a574a793a593a352a574a791a194527391739753945353413270547143717031))).map Grid.toRows)
private def box27919_6_gram65_run0 : Option (Grid 12) := box27919_6_gram65_run0Rows.map Grid.ofRows
private theorem box27919_6_gram65_run0_eq : (box27919_6_gram63_right.bind (run row27919Orientation.signs 18 0x32a5a395a574a793a593a352a574a791a194527391739753945353413270547143717031)) = box27919_6_gram65_run0 := by decide +kernel

private theorem box27919_6_gram65_run : box27919_6_gram63_right.bind (run row27919Orientation.signs 18 0x32a5a395a574a793a593a352a574a791a194527391739753945353413270547143717031) = box27919_6_gram65_run0 :=
  box27919_6_gram65_run0_eq

def box27919_6_gram65 : Tree 12 := .close 18 0x32a5a395a574a793a593a352a574a791a194527391739753945353413270547143717031
private theorem box27919_6_gram65_checked : box27919_6_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram63_right = true :=
  Tree.checkToFrom_close_eq box27919_6_gram65_run (by decide +kernel)

def box27919_6_gram63 : Tree 12 := .split 2 0x32707031 1 7 (-72463746761279) box27919_6_gram64 box27919_6_gram65
private theorem box27919_6_gram63_checked : box27919_6_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram59_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram63_run box27919_6_gram63_left_eq box27919_6_gram63_right_eq box27919_6_gram64_checked box27919_6_gram65_checked

def box27919_6_gram59 : Tree 12 := .split 0 0x0 3 7 (54997200536177) box27919_6_gram60 box27919_6_gram63
private theorem box27919_6_gram59_checked : box27919_6_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram53_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram59_run box27919_6_gram59_left_eq box27919_6_gram59_right_eq box27919_6_gram60_checked box27919_6_gram63_checked

def box27919_6_gram53 : Tree 12 := .split 2 0x94759753 1 7 (-78285928836312) box27919_6_gram54 box27919_6_gram59
private theorem box27919_6_gram53_checked : box27919_6_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram53_run box27919_6_gram53_left_eq box27919_6_gram53_right_eq box27919_6_gram54_checked box27919_6_gram59_checked

def box27919_6_gram41 : Tree 12 := .split 3 0x854143755471 3 7 (43352836386111) box27919_6_gram42 box27919_6_gram53
private theorem box27919_6_gram41_checked : box27919_6_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box27919_6_gram41_run box27919_6_gram41_left_eq box27919_6_gram41_right_eq box27919_6_gram42_checked box27919_6_gram53_checked

def box27919_6_gram27 : Tree 12 := .split 1 0x9783 1 7 (-89930292986378) box27919_6_gram28 box27919_6_gram41
theorem box27919_6_gram27_checked : box27919_6_gram27.checkToFrom row27919Orientation.signs (fun _ => false) box27919_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box27919_6_gram27_run box27919_6_gram27_left_eq box27919_6_gram27_right_eq box27919_6_gram28_checked box27919_6_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
