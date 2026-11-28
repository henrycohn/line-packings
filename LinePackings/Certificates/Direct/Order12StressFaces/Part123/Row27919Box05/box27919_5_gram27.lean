module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box05.Bounds

/-! # Gram checks for row 27919 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram26_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_5_gram27_run0 : Option (Grid 12) := box27919_5_gram27_run0Rows.map Grid.ofRows
private theorem box27919_5_gram27_run0_eq : (box27919_5_gram26_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_5_gram27_run0 := by decide +kernel

private theorem box27919_5_gram27_run : box27919_5_gram26_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_5_gram27_run0 :=
  box27919_5_gram27_run0_eq

private def box27919_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram27_run0 0 0 1 7 (-89116408366095) false).map Grid.toRows)
private def box27919_5_gram27_left : Option (Grid 12) := box27919_5_gram27_leftRows.map Grid.ofRows
private theorem box27919_5_gram27_left_eq : splitChild? row27919Orientation.signs box27919_5_gram27_run0 0 0 1 7 (-89116408366095) false = box27919_5_gram27_left := by decide +kernel

private def box27919_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram27_run0 0 0 1 7 (-89116408366095) true).map Grid.toRows)
private def box27919_5_gram27_right : Option (Grid 12) := box27919_5_gram27_rightRows.map Grid.ofRows
private theorem box27919_5_gram27_right_eq : splitChild? row27919Orientation.signs box27919_5_gram27_run0 0 0 1 7 (-89116408366095) true = box27919_5_gram27_right := by decide +kernel

private def box27919_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram27_left.bind (run row27919Orientation.signs 2 0x94505471))).map Grid.toRows)
private def box27919_5_gram28_run0 : Option (Grid 12) := box27919_5_gram28_run0Rows.map Grid.ofRows
private theorem box27919_5_gram28_run0_eq : (box27919_5_gram27_left.bind (run row27919Orientation.signs 2 0x94505471)) = box27919_5_gram28_run0 := by decide +kernel

private theorem box27919_5_gram28_run : box27919_5_gram27_left.bind (run row27919Orientation.signs 2 0x94505471) = box27919_5_gram28_run0 :=
  box27919_5_gram28_run0_eq

private def box27919_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram28_run0 0 0 3 7 (42361172280489) false).map Grid.toRows)
private def box27919_5_gram28_left : Option (Grid 12) := box27919_5_gram28_leftRows.map Grid.ofRows
private theorem box27919_5_gram28_left_eq : splitChild? row27919Orientation.signs box27919_5_gram28_run0 0 0 3 7 (42361172280489) false = box27919_5_gram28_left := by decide +kernel

private def box27919_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram28_run0 0 0 3 7 (42361172280489) true).map Grid.toRows)
private def box27919_5_gram28_right : Option (Grid 12) := box27919_5_gram28_rightRows.map Grid.ofRows
private theorem box27919_5_gram28_right_eq : splitChild? row27919Orientation.signs box27919_5_gram28_run0 0 0 3 7 (42361172280489) true = box27919_5_gram28_right := by decide +kernel

private def box27919_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram28_left.bind (run row27919Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27919_5_gram29_run0 : Option (Grid 12) := box27919_5_gram29_run0Rows.map Grid.ofRows
private theorem box27919_5_gram29_run0_eq : (box27919_5_gram28_left.bind (run row27919Orientation.signs 1 0x4375)) = box27919_5_gram29_run0 := by decide +kernel

private theorem box27919_5_gram29_run : box27919_5_gram28_left.bind (run row27919Orientation.signs 1 0x4375) = box27919_5_gram29_run0 :=
  box27919_5_gram29_run0_eq

private def box27919_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram29_run0 0 0 1 7 (-100805217387497) false).map Grid.toRows)
private def box27919_5_gram29_left : Option (Grid 12) := box27919_5_gram29_leftRows.map Grid.ofRows
private theorem box27919_5_gram29_left_eq : splitChild? row27919Orientation.signs box27919_5_gram29_run0 0 0 1 7 (-100805217387497) false = box27919_5_gram29_left := by decide +kernel

private def box27919_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram29_run0 0 0 1 7 (-100805217387497) true).map Grid.toRows)
private def box27919_5_gram29_right : Option (Grid 12) := box27919_5_gram29_rightRows.map Grid.ofRows
private theorem box27919_5_gram29_right_eq : splitChild? row27919Orientation.signs box27919_5_gram29_run0 0 0 1 7 (-100805217387497) true = box27919_5_gram29_right := by decide +kernel

private def box27919_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram29_left.bind (run row27919Orientation.signs 28 0xa593a592a352a53292a5a395a574a253a73192b6a395a574a174b2539253a791b375a194527391739753945353413270b781547143717031))).map Grid.toRows)
private def box27919_5_gram30_run0 : Option (Grid 12) := box27919_5_gram30_run0Rows.map Grid.ofRows
private theorem box27919_5_gram30_run0_eq : (box27919_5_gram29_left.bind (run row27919Orientation.signs 28 0xa593a592a352a53292a5a395a574a253a73192b6a395a574a174b2539253a791b375a194527391739753945353413270b781547143717031)) = box27919_5_gram30_run0 := by decide +kernel

private theorem box27919_5_gram30_run : box27919_5_gram29_left.bind (run row27919Orientation.signs 28 0xa593a592a352a53292a5a395a574a253a73192b6a395a574a174b2539253a791b375a194527391739753945353413270b781547143717031) = box27919_5_gram30_run0 :=
  box27919_5_gram30_run0_eq

def box27919_5_gram30 : Tree 12 := .close 28 0xa593a592a352a53292a5a395a574a253a73192b6a395a574a174b2539253a791b375a194527391739753945353413270b781547143717031
private theorem box27919_5_gram30_checked : box27919_5_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram30_run (by decide +kernel)

private def box27919_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram29_right.bind (run row27919Orientation.signs 4 0x5341547143717031))).map Grid.toRows)
private def box27919_5_gram31_run0 : Option (Grid 12) := box27919_5_gram31_run0Rows.map Grid.ofRows
private theorem box27919_5_gram31_run0_eq : (box27919_5_gram29_right.bind (run row27919Orientation.signs 4 0x5341547143717031)) = box27919_5_gram31_run0 := by decide +kernel

private theorem box27919_5_gram31_run : box27919_5_gram29_right.bind (run row27919Orientation.signs 4 0x5341547143717031) = box27919_5_gram31_run0 :=
  box27919_5_gram31_run0_eq

private def box27919_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram31_run0 0 0 3 7 (30672363259087) false).map Grid.toRows)
private def box27919_5_gram31_left : Option (Grid 12) := box27919_5_gram31_leftRows.map Grid.ofRows
private theorem box27919_5_gram31_left_eq : splitChild? row27919Orientation.signs box27919_5_gram31_run0 0 0 3 7 (30672363259087) false = box27919_5_gram31_left := by decide +kernel

private def box27919_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram31_run0 0 0 3 7 (30672363259087) true).map Grid.toRows)
private def box27919_5_gram31_right : Option (Grid 12) := box27919_5_gram31_rightRows.map Grid.ofRows
private theorem box27919_5_gram31_right_eq : splitChild? row27919Orientation.signs box27919_5_gram31_run0 0 0 3 7 (30672363259087) true = box27919_5_gram31_right := by decide +kernel

private def box27919_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram31_left.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_5_gram32_run0 : Option (Grid 12) := box27919_5_gram32_run0Rows.map Grid.ofRows
private theorem box27919_5_gram32_run0_eq : (box27919_5_gram31_left.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031)) = box27919_5_gram32_run0 := by decide +kernel

private theorem box27919_5_gram32_run : box27919_5_gram31_left.bind (run row27919Orientation.signs 12 0x32a5a395a5745273a7913270a19491739753945343717031) = box27919_5_gram32_run0 :=
  box27919_5_gram32_run0_eq

def box27919_5_gram32 : Tree 12 := .close 12 0x32a5a395a5745273a7913270a19491739753945343717031
private theorem box27919_5_gram32_checked : box27919_5_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram32_run (by decide +kernel)

private def box27919_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram31_right.bind (run row27919Orientation.signs 21 0x52a992a5a295a574a274527392534253a791327092b6b286a19482735273917397539453437170313270))).map Grid.toRows)
private def box27919_5_gram33_run0 : Option (Grid 12) := box27919_5_gram33_run0Rows.map Grid.ofRows
private theorem box27919_5_gram33_run0_eq : (box27919_5_gram31_right.bind (run row27919Orientation.signs 21 0x52a992a5a295a574a274527392534253a791327092b6b286a19482735273917397539453437170313270)) = box27919_5_gram33_run0 := by decide +kernel

private theorem box27919_5_gram33_run : box27919_5_gram31_right.bind (run row27919Orientation.signs 21 0x52a992a5a295a574a274527392534253a791327092b6b286a19482735273917397539453437170313270) = box27919_5_gram33_run0 :=
  box27919_5_gram33_run0_eq

def box27919_5_gram33 : Tree 12 := .close 21 0x52a992a5a295a574a274527392534253a791327092b6b286a19482735273917397539453437170313270
private theorem box27919_5_gram33_checked : box27919_5_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram33_run (by decide +kernel)

def box27919_5_gram31 : Tree 12 := .split 4 0x5341547143717031 3 7 (30672363259087) box27919_5_gram32 box27919_5_gram33
private theorem box27919_5_gram31_checked : box27919_5_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram31_run box27919_5_gram31_left_eq box27919_5_gram31_right_eq box27919_5_gram32_checked box27919_5_gram33_checked

def box27919_5_gram29 : Tree 12 := .split 1 0x4375 1 7 (-100805217387497) box27919_5_gram30 box27919_5_gram31
private theorem box27919_5_gram29_checked : box27919_5_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram29_run box27919_5_gram29_left_eq box27919_5_gram29_right_eq box27919_5_gram30_checked box27919_5_gram31_checked

private def box27919_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram28_right.bind (run row27919Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27919_5_gram34_run0 : Option (Grid 12) := box27919_5_gram34_run0Rows.map Grid.ofRows
private theorem box27919_5_gram34_run0_eq : (box27919_5_gram28_right.bind (run row27919Orientation.signs 1 0x4375)) = box27919_5_gram34_run0 := by decide +kernel

private theorem box27919_5_gram34_run : box27919_5_gram28_right.bind (run row27919Orientation.signs 1 0x4375) = box27919_5_gram34_run0 :=
  box27919_5_gram34_run0_eq

private def box27919_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram34_run0 0 0 1 7 (-100805217387497) false).map Grid.toRows)
private def box27919_5_gram34_left : Option (Grid 12) := box27919_5_gram34_leftRows.map Grid.ofRows
private theorem box27919_5_gram34_left_eq : splitChild? row27919Orientation.signs box27919_5_gram34_run0 0 0 1 7 (-100805217387497) false = box27919_5_gram34_left := by decide +kernel

private def box27919_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram34_run0 0 0 1 7 (-100805217387497) true).map Grid.toRows)
private def box27919_5_gram34_right : Option (Grid 12) := box27919_5_gram34_rightRows.map Grid.ofRows
private theorem box27919_5_gram34_right_eq : splitChild? row27919Orientation.signs box27919_5_gram34_run0 0 0 1 7 (-100805217387497) true = box27919_5_gram34_right := by decide +kernel

private def box27919_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram34_left.bind (run row27919Orientation.signs 8 0x85415341321021735471437182713210))).map Grid.toRows)
private def box27919_5_gram35_run0 : Option (Grid 12) := box27919_5_gram35_run0Rows.map Grid.ofRows
private theorem box27919_5_gram35_run0_eq : (box27919_5_gram34_left.bind (run row27919Orientation.signs 8 0x85415341321021735471437182713210)) = box27919_5_gram35_run0 := by decide +kernel

private theorem box27919_5_gram35_run : box27919_5_gram34_left.bind (run row27919Orientation.signs 8 0x85415341321021735471437182713210) = box27919_5_gram35_run0 :=
  box27919_5_gram35_run0_eq

private def box27919_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram35_run0 0 0 3 7 (54049981301890) false).map Grid.toRows)
private def box27919_5_gram35_left : Option (Grid 12) := box27919_5_gram35_leftRows.map Grid.ofRows
private theorem box27919_5_gram35_left_eq : splitChild? row27919Orientation.signs box27919_5_gram35_run0 0 0 3 7 (54049981301890) false = box27919_5_gram35_left := by decide +kernel

private def box27919_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram35_run0 0 0 3 7 (54049981301890) true).map Grid.toRows)
private def box27919_5_gram35_right : Option (Grid 12) := box27919_5_gram35_rightRows.map Grid.ofRows
private theorem box27919_5_gram35_right_eq : splitChild? row27919Orientation.signs box27919_5_gram35_run0 0 0 3 7 (54049981301890) true = box27919_5_gram35_right := by decide +kernel

private def box27919_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram35_left.bind (run row27919Orientation.signs 18 0x217552a3a593a352213032a5a395a5745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_5_gram36_run0 : Option (Grid 12) := box27919_5_gram36_run0Rows.map Grid.ofRows
private theorem box27919_5_gram36_run0_eq : (box27919_5_gram35_left.bind (run row27919Orientation.signs 18 0x217552a3a593a352213032a5a395a5745273a79153413270a19491739753945343717031)) = box27919_5_gram36_run0 := by decide +kernel

private theorem box27919_5_gram36_run : box27919_5_gram35_left.bind (run row27919Orientation.signs 18 0x217552a3a593a352213032a5a395a5745273a79153413270a19491739753945343717031) = box27919_5_gram36_run0 :=
  box27919_5_gram36_run0_eq

def box27919_5_gram36 : Tree 12 := .close 18 0x217552a3a593a352213032a5a395a5745273a79153413270a19491739753945343717031
private theorem box27919_5_gram36_checked : box27919_5_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram36_run (by decide +kernel)

private def box27919_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram35_right.bind (run row27919Orientation.signs 32 0x50a4a574a074a754a593a753a062a352a590321052878273a253a543a0628541a0315021213032105287a395a2956084a574a1748273a2539253a543a7918471a54140313270213032105287a394a1948573827391738173217390738073507397539453437132717031))).map Grid.toRows)
private def box27919_5_gram37_run0 : Option (Grid 12) := box27919_5_gram37_run0Rows.map Grid.ofRows
private theorem box27919_5_gram37_run0_eq : (box27919_5_gram35_right.bind (run row27919Orientation.signs 32 0x50a4a574a074a754a593a753a062a352a590321052878273a253a543a0628541a0315021213032105287a395a2956084a574a1748273a2539253a543a7918471a54140313270213032105287a394a1948573827391738173217390738073507397539453437132717031)) = box27919_5_gram37_run0 := by decide +kernel

private def box27919_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram37_run0.bind (run row27919Orientation.signs 21 0x50a4a574a074a754a593a753a062a352a590321052878273a253a543a0628541a0315021213032105287))).map Grid.toRows)
private def box27919_5_gram37_run32 : Option (Grid 12) := box27919_5_gram37_run32Rows.map Grid.ofRows
private theorem box27919_5_gram37_run32_eq : (box27919_5_gram37_run0.bind (run row27919Orientation.signs 21 0x50a4a574a074a754a593a753a062a352a590321052878273a253a543a0628541a0315021213032105287)) = box27919_5_gram37_run32 := by decide +kernel

private theorem box27919_5_gram37_run : box27919_5_gram35_right.bind (run row27919Orientation.signs 53 0x50a4a574a074a754a593a753a062a352a590321052878273a253a543a0628541a0315021213032105287a395a2956084a574a1748273a2539253a543a7918471a54140313270213032105287a394a1948573827391738173217390738073507397539453437132717031) = box27919_5_gram37_run32 :=
  run_from_eq row27919Orientation.signs 32 21 0x50a4a574a074a754a593a753a062a352a590321052878273a253a543a0628541a0315021213032105287a395a2956084a574a1748273a2539253a543a7918471a54140313270213032105287a394a1948573827391738173217390738073507397539453437132717031 box27919_5_gram37_run0_eq (box27919_5_gram37_run32_eq)

def box27919_5_gram37 : Tree 12 := .close 53 0x50a4a574a074a754a593a753a062a352a590321052878273a253a543a0628541a0315021213032105287a395a2956084a574a1748273a2539253a543a7918471a54140313270213032105287a394a1948573827391738173217390738073507397539453437132717031
private theorem box27919_5_gram37_checked : box27919_5_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram37_run (by decide +kernel)

def box27919_5_gram35 : Tree 12 := .split 8 0x85415341321021735471437182713210 3 7 (54049981301890) box27919_5_gram36 box27919_5_gram37
private theorem box27919_5_gram35_checked : box27919_5_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram35_run box27919_5_gram35_left_eq box27919_5_gram35_right_eq box27919_5_gram36_checked box27919_5_gram37_checked

private def box27919_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram34_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_5_gram38_run0 : Option (Grid 12) := box27919_5_gram38_run0Rows.map Grid.ofRows
private theorem box27919_5_gram38_run0_eq : (box27919_5_gram34_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_5_gram38_run0 := by decide +kernel

private theorem box27919_5_gram38_run : box27919_5_gram34_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_5_gram38_run0 :=
  box27919_5_gram38_run0_eq

private def box27919_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram38_run0 0 0 3 7 (54049981301890) false).map Grid.toRows)
private def box27919_5_gram38_left : Option (Grid 12) := box27919_5_gram38_leftRows.map Grid.ofRows
private theorem box27919_5_gram38_left_eq : splitChild? row27919Orientation.signs box27919_5_gram38_run0 0 0 3 7 (54049981301890) false = box27919_5_gram38_left := by decide +kernel

private def box27919_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram38_run0 0 0 3 7 (54049981301890) true).map Grid.toRows)
private def box27919_5_gram38_right : Option (Grid 12) := box27919_5_gram38_rightRows.map Grid.ofRows
private theorem box27919_5_gram38_right_eq : splitChild? row27919Orientation.signs box27919_5_gram38_run0 0 0 3 7 (54049981301890) true = box27919_5_gram38_right := by decide +kernel

private def box27919_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram38_left.bind (run row27919Orientation.signs 18 0xa1323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_5_gram39_run0 : Option (Grid 12) := box27919_5_gram39_run0Rows.map Grid.ofRows
private theorem box27919_5_gram39_run0_eq : (box27919_5_gram38_left.bind (run row27919Orientation.signs 18 0xa1323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031)) = box27919_5_gram39_run0 := by decide +kernel

private theorem box27919_5_gram39_run : box27919_5_gram38_left.bind (run row27919Orientation.signs 18 0xa1323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031) = box27919_5_gram39_run0 :=
  box27919_5_gram39_run0_eq

def box27919_5_gram39 : Tree 12 := .close 18 0xa1323271a231213032a5a395a574a1745273a79153413270a19491739753945343717031
private theorem box27919_5_gram39_checked : box27919_5_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram39_run (by decide +kernel)

private def box27919_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram38_right.bind (run row27919Orientation.signs 21 0x52a9a574a793a593a2539253a352a395a57452739753a79153413270a194917397539453437132717031))).map Grid.toRows)
private def box27919_5_gram40_run0 : Option (Grid 12) := box27919_5_gram40_run0Rows.map Grid.ofRows
private theorem box27919_5_gram40_run0_eq : (box27919_5_gram38_right.bind (run row27919Orientation.signs 21 0x52a9a574a793a593a2539253a352a395a57452739753a79153413270a194917397539453437132717031)) = box27919_5_gram40_run0 := by decide +kernel

private theorem box27919_5_gram40_run : box27919_5_gram38_right.bind (run row27919Orientation.signs 21 0x52a9a574a793a593a2539253a352a395a57452739753a79153413270a194917397539453437132717031) = box27919_5_gram40_run0 :=
  box27919_5_gram40_run0_eq

def box27919_5_gram40 : Tree 12 := .close 21 0x52a9a574a793a593a2539253a352a395a57452739753a79153413270a194917397539453437132717031
private theorem box27919_5_gram40_checked : box27919_5_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram40_run (by decide +kernel)

def box27919_5_gram38 : Tree 12 := .split 3 0x534154714371 3 7 (54049981301890) box27919_5_gram39 box27919_5_gram40
private theorem box27919_5_gram38_checked : box27919_5_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram38_run box27919_5_gram38_left_eq box27919_5_gram38_right_eq box27919_5_gram39_checked box27919_5_gram40_checked

def box27919_5_gram34 : Tree 12 := .split 1 0x4375 1 7 (-100805217387497) box27919_5_gram35 box27919_5_gram38
private theorem box27919_5_gram34_checked : box27919_5_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram34_run box27919_5_gram34_left_eq box27919_5_gram34_right_eq box27919_5_gram35_checked box27919_5_gram38_checked

def box27919_5_gram28 : Tree 12 := .split 2 0x94505471 3 7 (42361172280489) box27919_5_gram29 box27919_5_gram34
private theorem box27919_5_gram28_checked : box27919_5_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram28_run box27919_5_gram28_left_eq box27919_5_gram28_right_eq box27919_5_gram29_checked box27919_5_gram34_checked

private def box27919_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram27_right.bind (run row27919Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27919_5_gram41_run0 : Option (Grid 12) := box27919_5_gram41_run0Rows.map Grid.ofRows
private theorem box27919_5_gram41_run0_eq : (box27919_5_gram27_right.bind (run row27919Orientation.signs 2 0x43755471)) = box27919_5_gram41_run0 := by decide +kernel

private theorem box27919_5_gram41_run : box27919_5_gram27_right.bind (run row27919Orientation.signs 2 0x43755471) = box27919_5_gram41_run0 :=
  box27919_5_gram41_run0_eq

private def box27919_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram41_run0 0 0 3 7 (42361172280489) false).map Grid.toRows)
private def box27919_5_gram41_left : Option (Grid 12) := box27919_5_gram41_leftRows.map Grid.ofRows
private theorem box27919_5_gram41_left_eq : splitChild? row27919Orientation.signs box27919_5_gram41_run0 0 0 3 7 (42361172280489) false = box27919_5_gram41_left := by decide +kernel

private def box27919_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram41_run0 0 0 3 7 (42361172280489) true).map Grid.toRows)
private def box27919_5_gram41_right : Option (Grid 12) := box27919_5_gram41_rightRows.map Grid.ofRows
private theorem box27919_5_gram41_right_eq : splitChild? row27919Orientation.signs box27919_5_gram41_run0 0 0 3 7 (42361172280489) true = box27919_5_gram41_right := by decide +kernel

private theorem box27919_5_gram42_run : box27919_5_gram41_left.bind (run row27919Orientation.signs 0 0x0) = box27919_5_gram41_left :=
  run_from_zero row27919Orientation.signs 0 box27919_5_gram41_left

private def box27919_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram41_left 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27919_5_gram42_left : Option (Grid 12) := box27919_5_gram42_leftRows.map Grid.ofRows
private theorem box27919_5_gram42_left_eq : splitChild? row27919Orientation.signs box27919_5_gram41_left 0 0 1 7 (-77427599344694) false = box27919_5_gram42_left := by decide +kernel

private def box27919_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram41_left 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27919_5_gram42_right : Option (Grid 12) := box27919_5_gram42_rightRows.map Grid.ofRows
private theorem box27919_5_gram42_right_eq : splitChild? row27919Orientation.signs box27919_5_gram41_left 0 0 1 7 (-77427599344694) true = box27919_5_gram42_right := by decide +kernel

private def box27919_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram42_left.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27919_5_gram43_run0 : Option (Grid 12) := box27919_5_gram43_run0Rows.map Grid.ofRows
private theorem box27919_5_gram43_run0_eq : (box27919_5_gram42_left.bind (run row27919Orientation.signs 1 0x5471)) = box27919_5_gram43_run0 := by decide +kernel

private theorem box27919_5_gram43_run : box27919_5_gram42_left.bind (run row27919Orientation.signs 1 0x5471) = box27919_5_gram43_run0 :=
  box27919_5_gram43_run0_eq

private def box27919_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram43_run0 0 0 3 7 (30672363259087) false).map Grid.toRows)
private def box27919_5_gram43_left : Option (Grid 12) := box27919_5_gram43_leftRows.map Grid.ofRows
private theorem box27919_5_gram43_left_eq : splitChild? row27919Orientation.signs box27919_5_gram43_run0 0 0 3 7 (30672363259087) false = box27919_5_gram43_left := by decide +kernel

private def box27919_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram43_run0 0 0 3 7 (30672363259087) true).map Grid.toRows)
private def box27919_5_gram43_right : Option (Grid 12) := box27919_5_gram43_rightRows.map Grid.ofRows
private theorem box27919_5_gram43_right_eq : splitChild? row27919Orientation.signs box27919_5_gram43_run0 0 0 3 7 (30672363259087) true = box27919_5_gram43_right := by decide +kernel

private def box27919_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram43_left.bind (run row27919Orientation.signs 20 0x52a9a295a574a27452739253a79142503250a1945273945032509173975390535341504140314371))).map Grid.toRows)
private def box27919_5_gram44_run0 : Option (Grid 12) := box27919_5_gram44_run0Rows.map Grid.ofRows
private theorem box27919_5_gram44_run0_eq : (box27919_5_gram43_left.bind (run row27919Orientation.signs 20 0x52a9a295a574a27452739253a79142503250a1945273945032509173975390535341504140314371)) = box27919_5_gram44_run0 := by decide +kernel

private theorem box27919_5_gram44_run : box27919_5_gram43_left.bind (run row27919Orientation.signs 20 0x52a9a295a574a27452739253a79142503250a1945273945032509173975390535341504140314371) = box27919_5_gram44_run0 :=
  box27919_5_gram44_run0_eq

def box27919_5_gram44 : Tree 12 := .close 20 0x52a9a295a574a27452739253a79142503250a1945273945032509173975390535341504140314371
private theorem box27919_5_gram44_checked : box27919_5_gram44.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram44_run (by decide +kernel)

private def box27919_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram43_right.bind (run row27919Orientation.signs 28 0x95a2a5323271213032a5a395a295a574a274a79192b6a194427094504250b286827352739173975392539053534150414031327043717031))).map Grid.toRows)
private def box27919_5_gram45_run0 : Option (Grid 12) := box27919_5_gram45_run0Rows.map Grid.ofRows
private theorem box27919_5_gram45_run0_eq : (box27919_5_gram43_right.bind (run row27919Orientation.signs 28 0x95a2a5323271213032a5a395a295a574a274a79192b6a194427094504250b286827352739173975392539053534150414031327043717031)) = box27919_5_gram45_run0 := by decide +kernel

private theorem box27919_5_gram45_run : box27919_5_gram43_right.bind (run row27919Orientation.signs 28 0x95a2a5323271213032a5a395a295a574a274a79192b6a194427094504250b286827352739173975392539053534150414031327043717031) = box27919_5_gram45_run0 :=
  box27919_5_gram45_run0_eq

def box27919_5_gram45 : Tree 12 := .close 28 0x95a2a5323271213032a5a395a295a574a274a79192b6a194427094504250b286827352739173975392539053534150414031327043717031
private theorem box27919_5_gram45_checked : box27919_5_gram45.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram45_run (by decide +kernel)

def box27919_5_gram43 : Tree 12 := .split 1 0x5471 3 7 (30672363259087) box27919_5_gram44 box27919_5_gram45
private theorem box27919_5_gram43_checked : box27919_5_gram43.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram43_run box27919_5_gram43_left_eq box27919_5_gram43_right_eq box27919_5_gram44_checked box27919_5_gram45_checked

private def box27919_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram42_right.bind (run row27919Orientation.signs 6 0x615253415471437150717031))).map Grid.toRows)
private def box27919_5_gram46_run0 : Option (Grid 12) := box27919_5_gram46_run0Rows.map Grid.ofRows
private theorem box27919_5_gram46_run0_eq : (box27919_5_gram42_right.bind (run row27919Orientation.signs 6 0x615253415471437150717031)) = box27919_5_gram46_run0 := by decide +kernel

private theorem box27919_5_gram46_run : box27919_5_gram42_right.bind (run row27919Orientation.signs 6 0x615253415471437150717031) = box27919_5_gram46_run0 :=
  box27919_5_gram46_run0_eq

private def box27919_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram46_run0 0 0 3 7 (30672363259087) false).map Grid.toRows)
private def box27919_5_gram46_left : Option (Grid 12) := box27919_5_gram46_leftRows.map Grid.ofRows
private theorem box27919_5_gram46_left_eq : splitChild? row27919Orientation.signs box27919_5_gram46_run0 0 0 3 7 (30672363259087) false = box27919_5_gram46_left := by decide +kernel

private def box27919_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram46_run0 0 0 3 7 (30672363259087) true).map Grid.toRows)
private def box27919_5_gram46_right : Option (Grid 12) := box27919_5_gram46_rightRows.map Grid.ofRows
private theorem box27919_5_gram46_right_eq : splitChild? row27919Orientation.signs box27919_5_gram46_run0 0 0 3 7 (30672363259087) true = box27919_5_gram46_right := by decide +kernel

private def box27919_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram46_left.bind (run row27919Orientation.signs 32 0x52a9a295a574a274a76492537632a79164816397619792b6a194b2839673763294504250325063b9b3876387b785857382735273917397539053b352968185715341504140313270618498738573847391738173975343717031))).map Grid.toRows)
private def box27919_5_gram47_run0 : Option (Grid 12) := box27919_5_gram47_run0Rows.map Grid.ofRows
private theorem box27919_5_gram47_run0_eq : (box27919_5_gram46_left.bind (run row27919Orientation.signs 32 0x52a9a295a574a274a76492537632a79164816397619792b6a194b2839673763294504250325063b9b3876387b785857382735273917397539053b352968185715341504140313270618498738573847391738173975343717031)) = box27919_5_gram47_run0 := by decide +kernel

private def box27919_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram47_run0.bind (run row27919Orientation.signs 13 0x52a9a295a574a274a76492537632a79164816397619792b6a194))).map Grid.toRows)
private def box27919_5_gram47_run32 : Option (Grid 12) := box27919_5_gram47_run32Rows.map Grid.ofRows
private theorem box27919_5_gram47_run32_eq : (box27919_5_gram47_run0.bind (run row27919Orientation.signs 13 0x52a9a295a574a274a76492537632a79164816397619792b6a194)) = box27919_5_gram47_run32 := by decide +kernel

private theorem box27919_5_gram47_run : box27919_5_gram46_left.bind (run row27919Orientation.signs 45 0x52a9a295a574a274a76492537632a79164816397619792b6a194b2839673763294504250325063b9b3876387b785857382735273917397539053b352968185715341504140313270618498738573847391738173975343717031) = box27919_5_gram47_run32 :=
  run_from_eq row27919Orientation.signs 32 13 0x52a9a295a574a274a76492537632a79164816397619792b6a194b2839673763294504250325063b9b3876387b785857382735273917397539053b352968185715341504140313270618498738573847391738173975343717031 box27919_5_gram47_run0_eq (box27919_5_gram47_run32_eq)

def box27919_5_gram47 : Tree 12 := .close 45 0x52a9a295a574a274a76492537632a79164816397619792b6a194b2839673763294504250325063b9b3876387b785857382735273917397539053b352968185715341504140313270618498738573847391738173975343717031
private theorem box27919_5_gram47_checked : box27919_5_gram47.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram47_run (by decide +kernel)

private def box27919_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram46_right.bind (run row27919Orientation.signs 20 0x32a5a395a574a793a593a3523250a574a791a1945273945032509173975390535341504140314371))).map Grid.toRows)
private def box27919_5_gram48_run0 : Option (Grid 12) := box27919_5_gram48_run0Rows.map Grid.ofRows
private theorem box27919_5_gram48_run0_eq : (box27919_5_gram46_right.bind (run row27919Orientation.signs 20 0x32a5a395a574a793a593a3523250a574a791a1945273945032509173975390535341504140314371)) = box27919_5_gram48_run0 := by decide +kernel

private theorem box27919_5_gram48_run : box27919_5_gram46_right.bind (run row27919Orientation.signs 20 0x32a5a395a574a793a593a3523250a574a791a1945273945032509173975390535341504140314371) = box27919_5_gram48_run0 :=
  box27919_5_gram48_run0_eq

def box27919_5_gram48 : Tree 12 := .close 20 0x32a5a395a574a793a593a3523250a574a791a1945273945032509173975390535341504140314371
private theorem box27919_5_gram48_checked : box27919_5_gram48.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram48_run (by decide +kernel)

def box27919_5_gram46 : Tree 12 := .split 6 0x615253415471437150717031 3 7 (30672363259087) box27919_5_gram47 box27919_5_gram48
private theorem box27919_5_gram46_checked : box27919_5_gram46.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram42_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram46_run box27919_5_gram46_left_eq box27919_5_gram46_right_eq box27919_5_gram47_checked box27919_5_gram48_checked

def box27919_5_gram42 : Tree 12 := .split 0 0x0 1 7 (-77427599344694) box27919_5_gram43 box27919_5_gram46
private theorem box27919_5_gram42_checked : box27919_5_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram41_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram42_run box27919_5_gram42_left_eq box27919_5_gram42_right_eq box27919_5_gram43_checked box27919_5_gram46_checked

private def box27919_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram41_right.bind (run row27919Orientation.signs 2 0x94759753))).map Grid.toRows)
private def box27919_5_gram49_run0 : Option (Grid 12) := box27919_5_gram49_run0Rows.map Grid.ofRows
private theorem box27919_5_gram49_run0_eq : (box27919_5_gram41_right.bind (run row27919Orientation.signs 2 0x94759753)) = box27919_5_gram49_run0 := by decide +kernel

private theorem box27919_5_gram49_run : box27919_5_gram41_right.bind (run row27919Orientation.signs 2 0x94759753) = box27919_5_gram49_run0 :=
  box27919_5_gram49_run0_eq

private def box27919_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram49_run0 0 0 1 7 (-77427599344694) false).map Grid.toRows)
private def box27919_5_gram49_left : Option (Grid 12) := box27919_5_gram49_leftRows.map Grid.ofRows
private theorem box27919_5_gram49_left_eq : splitChild? row27919Orientation.signs box27919_5_gram49_run0 0 0 1 7 (-77427599344694) false = box27919_5_gram49_left := by decide +kernel

private def box27919_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram49_run0 0 0 1 7 (-77427599344694) true).map Grid.toRows)
private def box27919_5_gram49_right : Option (Grid 12) := box27919_5_gram49_rightRows.map Grid.ofRows
private theorem box27919_5_gram49_right_eq : splitChild? row27919Orientation.signs box27919_5_gram49_run0 0 0 1 7 (-77427599344694) true = box27919_5_gram49_right := by decide +kernel

private def box27919_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram49_left.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_5_gram50_run0 : Option (Grid 12) := box27919_5_gram50_run0Rows.map Grid.ofRows
private theorem box27919_5_gram50_run0_eq : (box27919_5_gram49_left.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_5_gram50_run0 := by decide +kernel

private theorem box27919_5_gram50_run : box27919_5_gram49_left.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_5_gram50_run0 :=
  box27919_5_gram50_run0_eq

private def box27919_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram50_run0 0 0 3 7 (54049981301890) false).map Grid.toRows)
private def box27919_5_gram50_left : Option (Grid 12) := box27919_5_gram50_leftRows.map Grid.ofRows
private theorem box27919_5_gram50_left_eq : splitChild? row27919Orientation.signs box27919_5_gram50_run0 0 0 3 7 (54049981301890) false = box27919_5_gram50_left := by decide +kernel

private def box27919_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram50_run0 0 0 3 7 (54049981301890) true).map Grid.toRows)
private def box27919_5_gram50_right : Option (Grid 12) := box27919_5_gram50_rightRows.map Grid.ofRows
private theorem box27919_5_gram50_right_eq : splitChild? row27919Orientation.signs box27919_5_gram50_run0 0 0 3 7 (54049981301890) true = box27919_5_gram50_right := by decide +kernel

private def box27919_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram50_left.bind (run row27919Orientation.signs 17 0x32a5a395a574a593a352a791a574a1745273a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_5_gram51_run0 : Option (Grid 12) := box27919_5_gram51_run0Rows.map Grid.ofRows
private theorem box27919_5_gram51_run0_eq : (box27919_5_gram50_left.bind (run row27919Orientation.signs 17 0x32a5a395a574a593a352a791a574a1745273a7913270a19491739753945343717031)) = box27919_5_gram51_run0 := by decide +kernel

private theorem box27919_5_gram51_run : box27919_5_gram50_left.bind (run row27919Orientation.signs 17 0x32a5a395a574a593a352a791a574a1745273a7913270a19491739753945343717031) = box27919_5_gram51_run0 :=
  box27919_5_gram51_run0_eq

def box27919_5_gram51 : Tree 12 := .close 17 0x32a5a395a574a593a352a791a574a1745273a7913270a19491739753945343717031
private theorem box27919_5_gram51_checked : box27919_5_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram51_run (by decide +kernel)

private def box27919_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram50_right.bind (run row27919Orientation.signs 18 0x732032a5a395a574a793a593a352a574a791a19452739173975394535341327043717031))).map Grid.toRows)
private def box27919_5_gram52_run0 : Option (Grid 12) := box27919_5_gram52_run0Rows.map Grid.ofRows
private theorem box27919_5_gram52_run0_eq : (box27919_5_gram50_right.bind (run row27919Orientation.signs 18 0x732032a5a395a574a793a593a352a574a791a19452739173975394535341327043717031)) = box27919_5_gram52_run0 := by decide +kernel

private theorem box27919_5_gram52_run : box27919_5_gram50_right.bind (run row27919Orientation.signs 18 0x732032a5a395a574a793a593a352a574a791a19452739173975394535341327043717031) = box27919_5_gram52_run0 :=
  box27919_5_gram52_run0_eq

def box27919_5_gram52 : Tree 12 := .close 18 0x732032a5a395a574a793a593a352a574a791a19452739173975394535341327043717031
private theorem box27919_5_gram52_checked : box27919_5_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram52_run (by decide +kernel)

def box27919_5_gram50 : Tree 12 := .split 3 0x534154714371 3 7 (54049981301890) box27919_5_gram51 box27919_5_gram52
private theorem box27919_5_gram50_checked : box27919_5_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram50_run box27919_5_gram50_left_eq box27919_5_gram50_right_eq box27919_5_gram51_checked box27919_5_gram52_checked

private theorem box27919_5_gram53_run : box27919_5_gram49_right.bind (run row27919Orientation.signs 0 0x0) = box27919_5_gram49_right :=
  run_from_zero row27919Orientation.signs 0 box27919_5_gram49_right

private def box27919_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram49_right 0 0 3 7 (54049981301890) false).map Grid.toRows)
private def box27919_5_gram53_left : Option (Grid 12) := box27919_5_gram53_leftRows.map Grid.ofRows
private theorem box27919_5_gram53_left_eq : splitChild? row27919Orientation.signs box27919_5_gram49_right 0 0 3 7 (54049981301890) false = box27919_5_gram53_left := by decide +kernel

private def box27919_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram49_right 0 0 3 7 (54049981301890) true).map Grid.toRows)
private def box27919_5_gram53_right : Option (Grid 12) := box27919_5_gram53_rightRows.map Grid.ofRows
private theorem box27919_5_gram53_right_eq : splitChild? row27919Orientation.signs box27919_5_gram49_right 0 0 3 7 (54049981301890) true = box27919_5_gram53_right := by decide +kernel

private def box27919_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram53_left.bind (run row27919Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27919_5_gram54_run0 : Option (Grid 12) := box27919_5_gram54_run0Rows.map Grid.ofRows
private theorem box27919_5_gram54_run0_eq : (box27919_5_gram53_left.bind (run row27919Orientation.signs 2 0x32707031)) = box27919_5_gram54_run0 := by decide +kernel

private theorem box27919_5_gram54_run : box27919_5_gram53_left.bind (run row27919Orientation.signs 2 0x32707031) = box27919_5_gram54_run0 :=
  box27919_5_gram54_run0_eq

private def box27919_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram54_run0 0 0 1 7 (-71583194833993) false).map Grid.toRows)
private def box27919_5_gram54_left : Option (Grid 12) := box27919_5_gram54_leftRows.map Grid.ofRows
private theorem box27919_5_gram54_left_eq : splitChild? row27919Orientation.signs box27919_5_gram54_run0 0 0 1 7 (-71583194833993) false = box27919_5_gram54_left := by decide +kernel

private def box27919_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram54_run0 0 0 1 7 (-71583194833993) true).map Grid.toRows)
private def box27919_5_gram54_right : Option (Grid 12) := box27919_5_gram54_rightRows.map Grid.ofRows
private theorem box27919_5_gram54_right_eq : splitChild? row27919Orientation.signs box27919_5_gram54_run0 0 0 1 7 (-71583194833993) true = box27919_5_gram54_right := by decide +kernel

private def box27919_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram54_left.bind (run row27919Orientation.signs 18 0x52a9a295a574a2749253a79142313270a194527391732173975394535471537143717031))).map Grid.toRows)
private def box27919_5_gram55_run0 : Option (Grid 12) := box27919_5_gram55_run0Rows.map Grid.ofRows
private theorem box27919_5_gram55_run0_eq : (box27919_5_gram54_left.bind (run row27919Orientation.signs 18 0x52a9a295a574a2749253a79142313270a194527391732173975394535471537143717031)) = box27919_5_gram55_run0 := by decide +kernel

private theorem box27919_5_gram55_run : box27919_5_gram54_left.bind (run row27919Orientation.signs 18 0x52a9a295a574a2749253a79142313270a194527391732173975394535471537143717031) = box27919_5_gram55_run0 :=
  box27919_5_gram55_run0_eq

def box27919_5_gram55 : Tree 12 := .close 18 0x52a9a295a574a2749253a79142313270a194527391732173975394535471537143717031
private theorem box27919_5_gram55_checked : box27919_5_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram55_run (by decide +kernel)

private def box27919_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram54_right.bind (run row27919Orientation.signs 20 0x52a4a574a274a754a793a593a3524231a5742173a7913270527391739753a1435471537143717031))).map Grid.toRows)
private def box27919_5_gram56_run0 : Option (Grid 12) := box27919_5_gram56_run0Rows.map Grid.ofRows
private theorem box27919_5_gram56_run0_eq : (box27919_5_gram54_right.bind (run row27919Orientation.signs 20 0x52a4a574a274a754a793a593a3524231a5742173a7913270527391739753a1435471537143717031)) = box27919_5_gram56_run0 := by decide +kernel

private theorem box27919_5_gram56_run : box27919_5_gram54_right.bind (run row27919Orientation.signs 20 0x52a4a574a274a754a793a593a3524231a5742173a7913270527391739753a1435471537143717031) = box27919_5_gram56_run0 :=
  box27919_5_gram56_run0_eq

def box27919_5_gram56 : Tree 12 := .close 20 0x52a4a574a274a754a793a593a3524231a5742173a7913270527391739753a1435471537143717031
private theorem box27919_5_gram56_checked : box27919_5_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram56_run (by decide +kernel)

def box27919_5_gram54 : Tree 12 := .split 2 0x32707031 1 7 (-71583194833993) box27919_5_gram55 box27919_5_gram56
private theorem box27919_5_gram54_checked : box27919_5_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram53_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram54_run box27919_5_gram54_left_eq box27919_5_gram54_right_eq box27919_5_gram55_checked box27919_5_gram56_checked

private def box27919_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram53_right.bind (run row27919Orientation.signs 3 0x975353414371))).map Grid.toRows)
private def box27919_5_gram57_run0 : Option (Grid 12) := box27919_5_gram57_run0Rows.map Grid.ofRows
private theorem box27919_5_gram57_run0_eq : (box27919_5_gram53_right.bind (run row27919Orientation.signs 3 0x975353414371)) = box27919_5_gram57_run0 := by decide +kernel

private theorem box27919_5_gram57_run : box27919_5_gram53_right.bind (run row27919Orientation.signs 3 0x975353414371) = box27919_5_gram57_run0 :=
  box27919_5_gram57_run0_eq

private def box27919_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram57_run0 0 0 1 7 (-71583194833993) false).map Grid.toRows)
private def box27919_5_gram57_left : Option (Grid 12) := box27919_5_gram57_leftRows.map Grid.ofRows
private theorem box27919_5_gram57_left_eq : splitChild? row27919Orientation.signs box27919_5_gram57_run0 0 0 1 7 (-71583194833993) false = box27919_5_gram57_left := by decide +kernel

private def box27919_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_5_gram57_run0 0 0 1 7 (-71583194833993) true).map Grid.toRows)
private def box27919_5_gram57_right : Option (Grid 12) := box27919_5_gram57_rightRows.map Grid.ofRows
private theorem box27919_5_gram57_right_eq : splitChild? row27919Orientation.signs box27919_5_gram57_run0 0 0 1 7 (-71583194833993) true = box27919_5_gram57_right := by decide +kernel

private def box27919_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram57_left.bind (run row27919Orientation.signs 18 0xa5323271213032a5a395a5745273a79153413270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_5_gram58_run0 : Option (Grid 12) := box27919_5_gram58_run0Rows.map Grid.ofRows
private theorem box27919_5_gram58_run0_eq : (box27919_5_gram57_left.bind (run row27919Orientation.signs 18 0xa5323271213032a5a395a5745273a79153413270a1949173975394535471537143717031)) = box27919_5_gram58_run0 := by decide +kernel

private theorem box27919_5_gram58_run : box27919_5_gram57_left.bind (run row27919Orientation.signs 18 0xa5323271213032a5a395a5745273a79153413270a1949173975394535471537143717031) = box27919_5_gram58_run0 :=
  box27919_5_gram58_run0_eq

def box27919_5_gram58 : Tree 12 := .close 18 0xa5323271213032a5a395a5745273a79153413270a1949173975394535471537143717031
private theorem box27919_5_gram58_checked : box27919_5_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram57_left = true :=
  Tree.checkToFrom_close_eq box27919_5_gram58_run (by decide +kernel)

private def box27919_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_5_gram57_right.bind (run row27919Orientation.signs 16 0x32a5a395a574a793a593a352a5745273a791534132709173a143547143717031))).map Grid.toRows)
private def box27919_5_gram59_run0 : Option (Grid 12) := box27919_5_gram59_run0Rows.map Grid.ofRows
private theorem box27919_5_gram59_run0_eq : (box27919_5_gram57_right.bind (run row27919Orientation.signs 16 0x32a5a395a574a793a593a352a5745273a791534132709173a143547143717031)) = box27919_5_gram59_run0 := by decide +kernel

private theorem box27919_5_gram59_run : box27919_5_gram57_right.bind (run row27919Orientation.signs 16 0x32a5a395a574a793a593a352a5745273a791534132709173a143547143717031) = box27919_5_gram59_run0 :=
  box27919_5_gram59_run0_eq

def box27919_5_gram59 : Tree 12 := .close 16 0x32a5a395a574a793a593a352a5745273a791534132709173a143547143717031
private theorem box27919_5_gram59_checked : box27919_5_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram57_right = true :=
  Tree.checkToFrom_close_eq box27919_5_gram59_run (by decide +kernel)

def box27919_5_gram57 : Tree 12 := .split 3 0x975353414371 1 7 (-71583194833993) box27919_5_gram58 box27919_5_gram59
private theorem box27919_5_gram57_checked : box27919_5_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram53_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram57_run box27919_5_gram57_left_eq box27919_5_gram57_right_eq box27919_5_gram58_checked box27919_5_gram59_checked

def box27919_5_gram53 : Tree 12 := .split 0 0x0 3 7 (54049981301890) box27919_5_gram54 box27919_5_gram57
private theorem box27919_5_gram53_checked : box27919_5_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram49_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram53_run box27919_5_gram53_left_eq box27919_5_gram53_right_eq box27919_5_gram54_checked box27919_5_gram57_checked

def box27919_5_gram49 : Tree 12 := .split 2 0x94759753 1 7 (-77427599344694) box27919_5_gram50 box27919_5_gram53
private theorem box27919_5_gram49_checked : box27919_5_gram49.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram41_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram49_run box27919_5_gram49_left_eq box27919_5_gram49_right_eq box27919_5_gram50_checked box27919_5_gram53_checked

def box27919_5_gram41 : Tree 12 := .split 2 0x43755471 3 7 (42361172280489) box27919_5_gram42 box27919_5_gram49
private theorem box27919_5_gram41_checked : box27919_5_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box27919_5_gram41_run box27919_5_gram41_left_eq box27919_5_gram41_right_eq box27919_5_gram42_checked box27919_5_gram49_checked

def box27919_5_gram27 : Tree 12 := .split 1 0x9783 1 7 (-89116408366095) box27919_5_gram28 box27919_5_gram41
theorem box27919_5_gram27_checked : box27919_5_gram27.checkToFrom row27919Orientation.signs (fun _ => false) box27919_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box27919_5_gram27_run box27919_5_gram27_left_eq box27919_5_gram27_right_eq box27919_5_gram28_checked box27919_5_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
