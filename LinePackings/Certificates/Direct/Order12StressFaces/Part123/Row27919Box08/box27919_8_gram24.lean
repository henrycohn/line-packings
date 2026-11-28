module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box08.Bounds

/-! # Gram checks for row 27919 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram23_left.bind (run row27919Orientation.signs 2 0x54718271))).map Grid.toRows)
private def box27919_8_gram24_run0 : Option (Grid 12) := box27919_8_gram24_run0Rows.map Grid.ofRows
private theorem box27919_8_gram24_run0_eq : (box27919_8_gram23_left.bind (run row27919Orientation.signs 2 0x54718271)) = box27919_8_gram24_run0 := by decide +kernel

private theorem box27919_8_gram24_run : box27919_8_gram23_left.bind (run row27919Orientation.signs 2 0x54718271) = box27919_8_gram24_run0 :=
  box27919_8_gram24_run0_eq

private def box27919_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram24_run0 0 0 3 7 (45341255885944) false).map Grid.toRows)
private def box27919_8_gram24_left : Option (Grid 12) := box27919_8_gram24_leftRows.map Grid.ofRows
private theorem box27919_8_gram24_left_eq : splitChild? row27919Orientation.signs box27919_8_gram24_run0 0 0 3 7 (45341255885944) false = box27919_8_gram24_left := by decide +kernel

private def box27919_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram24_run0 0 0 3 7 (45341255885944) true).map Grid.toRows)
private def box27919_8_gram24_right : Option (Grid 12) := box27919_8_gram24_rightRows.map Grid.ofRows
private theorem box27919_8_gram24_right_eq : splitChild? row27919Orientation.signs box27919_8_gram24_run0 0 0 3 7 (45341255885944) true = box27919_8_gram24_right := by decide +kernel

private def box27919_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram24_left.bind (run row27919Orientation.signs 5 0x94759753534143759783))).map Grid.toRows)
private def box27919_8_gram25_run0 : Option (Grid 12) := box27919_8_gram25_run0Rows.map Grid.ofRows
private theorem box27919_8_gram25_run0_eq : (box27919_8_gram24_left.bind (run row27919Orientation.signs 5 0x94759753534143759783)) = box27919_8_gram25_run0 := by decide +kernel

private theorem box27919_8_gram25_run : box27919_8_gram24_left.bind (run row27919Orientation.signs 5 0x94759753534143759783) = box27919_8_gram25_run0 :=
  box27919_8_gram25_run0_eq

private def box27919_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram25_run0 0 0 1 7 (-103116809605574) false).map Grid.toRows)
private def box27919_8_gram25_left : Option (Grid 12) := box27919_8_gram25_leftRows.map Grid.ofRows
private theorem box27919_8_gram25_left_eq : splitChild? row27919Orientation.signs box27919_8_gram25_run0 0 0 1 7 (-103116809605574) false = box27919_8_gram25_left := by decide +kernel

private def box27919_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram25_run0 0 0 1 7 (-103116809605574) true).map Grid.toRows)
private def box27919_8_gram25_right : Option (Grid 12) := box27919_8_gram25_rightRows.map Grid.ofRows
private theorem box27919_8_gram25_right_eq : splitChild? row27919Orientation.signs box27919_8_gram25_run0 0 0 1 7 (-103116809605574) true = box27919_8_gram25_right := by decide +kernel

private def box27919_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram25_left.bind (run row27919Orientation.signs 8 0x92b65341b287b7815471437182717031))).map Grid.toRows)
private def box27919_8_gram26_run0 : Option (Grid 12) := box27919_8_gram26_run0Rows.map Grid.ofRows
private theorem box27919_8_gram26_run0_eq : (box27919_8_gram25_left.bind (run row27919Orientation.signs 8 0x92b65341b287b7815471437182717031)) = box27919_8_gram26_run0 := by decide +kernel

private theorem box27919_8_gram26_run : box27919_8_gram25_left.bind (run row27919Orientation.signs 8 0x92b65341b287b7815471437182717031) = box27919_8_gram26_run0 :=
  box27919_8_gram26_run0_eq

private def box27919_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram26_run0 0 0 3 7 (33786145142018) false).map Grid.toRows)
private def box27919_8_gram26_left : Option (Grid 12) := box27919_8_gram26_leftRows.map Grid.ofRows
private theorem box27919_8_gram26_left_eq : splitChild? row27919Orientation.signs box27919_8_gram26_run0 0 0 3 7 (33786145142018) false = box27919_8_gram26_left := by decide +kernel

private def box27919_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram26_run0 0 0 3 7 (33786145142018) true).map Grid.toRows)
private def box27919_8_gram26_right : Option (Grid 12) := box27919_8_gram26_rightRows.map Grid.ofRows
private theorem box27919_8_gram26_right_eq : splitChild? row27919Orientation.signs box27919_8_gram26_run0 0 0 3 7 (33786145142018) true = box27919_8_gram26_right := by decide +kernel

private def box27919_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram26_left.bind (run row27919Orientation.signs 20 0x312021a992a532a5a395a295a574a17452739253a7913270a1945273917397539453437170313270))).map Grid.toRows)
private def box27919_8_gram27_run0 : Option (Grid 12) := box27919_8_gram27_run0Rows.map Grid.ofRows
private theorem box27919_8_gram27_run0_eq : (box27919_8_gram26_left.bind (run row27919Orientation.signs 20 0x312021a992a532a5a395a295a574a17452739253a7913270a1945273917397539453437170313270)) = box27919_8_gram27_run0 := by decide +kernel

private theorem box27919_8_gram27_run : box27919_8_gram26_left.bind (run row27919Orientation.signs 20 0x312021a992a532a5a395a295a574a17452739253a7913270a1945273917397539453437170313270) = box27919_8_gram27_run0 :=
  box27919_8_gram27_run0_eq

def box27919_8_gram27 : Tree 12 := .close 20 0x312021a992a532a5a395a295a574a17452739253a7913270a1945273917397539453437170313270
private theorem box27919_8_gram27_checked : box27919_8_gram27.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram27_run (by decide +kernel)

private def box27919_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram26_right.bind (run row27919Orientation.signs 31 0x321021a992a532a5a395a574a174a793a5939753a2539253a3525287a395a57485738273a791854153413270a19491738173217397539453437170313270))).map Grid.toRows)
private def box27919_8_gram28_run0 : Option (Grid 12) := box27919_8_gram28_run0Rows.map Grid.ofRows
private theorem box27919_8_gram28_run0_eq : (box27919_8_gram26_right.bind (run row27919Orientation.signs 31 0x321021a992a532a5a395a574a174a793a5939753a2539253a3525287a395a57485738273a791854153413270a19491738173217397539453437170313270)) = box27919_8_gram28_run0 := by decide +kernel

private theorem box27919_8_gram28_run : box27919_8_gram26_right.bind (run row27919Orientation.signs 31 0x321021a992a532a5a395a574a174a793a5939753a2539253a3525287a395a57485738273a791854153413270a19491738173217397539453437170313270) = box27919_8_gram28_run0 :=
  box27919_8_gram28_run0_eq

def box27919_8_gram28 : Tree 12 := .close 31 0x321021a992a532a5a395a574a174a793a5939753a2539253a3525287a395a57485738273a791854153413270a19491738173217397539453437170313270
private theorem box27919_8_gram28_checked : box27919_8_gram28.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram28_run (by decide +kernel)

def box27919_8_gram26 : Tree 12 := .split 8 0x92b65341b287b7815471437182717031 3 7 (33786145142018) box27919_8_gram27 box27919_8_gram28
private theorem box27919_8_gram26_checked : box27919_8_gram26.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram26_run box27919_8_gram26_left_eq box27919_8_gram26_right_eq box27919_8_gram27_checked box27919_8_gram28_checked

private def box27919_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram25_right.bind (run row27919Orientation.signs 4 0x5341547143717031))).map Grid.toRows)
private def box27919_8_gram29_run0 : Option (Grid 12) := box27919_8_gram29_run0Rows.map Grid.ofRows
private theorem box27919_8_gram29_run0_eq : (box27919_8_gram25_right.bind (run row27919Orientation.signs 4 0x5341547143717031)) = box27919_8_gram29_run0 := by decide +kernel

private theorem box27919_8_gram29_run : box27919_8_gram25_right.bind (run row27919Orientation.signs 4 0x5341547143717031) = box27919_8_gram29_run0 :=
  box27919_8_gram29_run0_eq

private def box27919_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram29_run0 0 0 3 7 (33786145142018) false).map Grid.toRows)
private def box27919_8_gram29_left : Option (Grid 12) := box27919_8_gram29_leftRows.map Grid.ofRows
private theorem box27919_8_gram29_left_eq : splitChild? row27919Orientation.signs box27919_8_gram29_run0 0 0 3 7 (33786145142018) false = box27919_8_gram29_left := by decide +kernel

private def box27919_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram29_run0 0 0 3 7 (33786145142018) true).map Grid.toRows)
private def box27919_8_gram29_right : Option (Grid 12) := box27919_8_gram29_rightRows.map Grid.ofRows
private theorem box27919_8_gram29_right_eq : splitChild? row27919Orientation.signs box27919_8_gram29_run0 0 0 3 7 (33786145142018) true = box27919_8_gram29_right := by decide +kernel

private def box27919_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram29_left.bind (run row27919Orientation.signs 23 0xa592a53292a5a395a295a574a2749253a7914231327092b6b286a194827352739173217397539453437170313270))).map Grid.toRows)
private def box27919_8_gram30_run0 : Option (Grid 12) := box27919_8_gram30_run0Rows.map Grid.ofRows
private theorem box27919_8_gram30_run0_eq : (box27919_8_gram29_left.bind (run row27919Orientation.signs 23 0xa592a53292a5a395a295a574a2749253a7914231327092b6b286a194827352739173217397539453437170313270)) = box27919_8_gram30_run0 := by decide +kernel

private theorem box27919_8_gram30_run : box27919_8_gram29_left.bind (run row27919Orientation.signs 23 0xa592a53292a5a395a295a574a2749253a7914231327092b6b286a194827352739173217397539453437170313270) = box27919_8_gram30_run0 :=
  box27919_8_gram30_run0_eq

def box27919_8_gram30 : Tree 12 := .close 23 0xa592a53292a5a395a295a574a2749253a7914231327092b6b286a194827352739173217397539453437170313270
private theorem box27919_8_gram30_checked : box27919_8_gram30.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram30_run (by decide +kernel)

private def box27919_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram29_right.bind (run row27919Orientation.signs 23 0x52a992a5a295a574a2749253a791a174527391739753a791534142313270a1949173217397539453437170313270))).map Grid.toRows)
private def box27919_8_gram31_run0 : Option (Grid 12) := box27919_8_gram31_run0Rows.map Grid.ofRows
private theorem box27919_8_gram31_run0_eq : (box27919_8_gram29_right.bind (run row27919Orientation.signs 23 0x52a992a5a295a574a2749253a791a174527391739753a791534142313270a1949173217397539453437170313270)) = box27919_8_gram31_run0 := by decide +kernel

private theorem box27919_8_gram31_run : box27919_8_gram29_right.bind (run row27919Orientation.signs 23 0x52a992a5a295a574a2749253a791a174527391739753a791534142313270a1949173217397539453437170313270) = box27919_8_gram31_run0 :=
  box27919_8_gram31_run0_eq

def box27919_8_gram31 : Tree 12 := .close 23 0x52a992a5a295a574a2749253a791a174527391739753a791534142313270a1949173217397539453437170313270
private theorem box27919_8_gram31_checked : box27919_8_gram31.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram31_run (by decide +kernel)

def box27919_8_gram29 : Tree 12 := .split 4 0x5341547143717031 3 7 (33786145142018) box27919_8_gram30 box27919_8_gram31
private theorem box27919_8_gram29_checked : box27919_8_gram29.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram25_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram29_run box27919_8_gram29_left_eq box27919_8_gram29_right_eq box27919_8_gram30_checked box27919_8_gram31_checked

def box27919_8_gram25 : Tree 12 := .split 5 0x94759753534143759783 1 7 (-103116809605574) box27919_8_gram26 box27919_8_gram29
private theorem box27919_8_gram25_checked : box27919_8_gram25.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram25_run box27919_8_gram25_left_eq box27919_8_gram25_right_eq box27919_8_gram26_checked box27919_8_gram29_checked

private def box27919_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram24_right.bind (run row27919Orientation.signs 2 0x43755371))).map Grid.toRows)
private def box27919_8_gram32_run0 : Option (Grid 12) := box27919_8_gram32_run0Rows.map Grid.ofRows
private theorem box27919_8_gram32_run0_eq : (box27919_8_gram24_right.bind (run row27919Orientation.signs 2 0x43755371)) = box27919_8_gram32_run0 := by decide +kernel

private theorem box27919_8_gram32_run : box27919_8_gram24_right.bind (run row27919Orientation.signs 2 0x43755371) = box27919_8_gram32_run0 :=
  box27919_8_gram32_run0_eq

private def box27919_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram32_run0 0 0 1 7 (-103116809605574) false).map Grid.toRows)
private def box27919_8_gram32_left : Option (Grid 12) := box27919_8_gram32_leftRows.map Grid.ofRows
private theorem box27919_8_gram32_left_eq : splitChild? row27919Orientation.signs box27919_8_gram32_run0 0 0 1 7 (-103116809605574) false = box27919_8_gram32_left := by decide +kernel

private def box27919_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram32_run0 0 0 1 7 (-103116809605574) true).map Grid.toRows)
private def box27919_8_gram32_right : Option (Grid 12) := box27919_8_gram32_rightRows.map Grid.ofRows
private theorem box27919_8_gram32_right_eq : splitChild? row27919Orientation.signs box27919_8_gram32_run0 0 0 1 7 (-103116809605574) true = box27919_8_gram32_right := by decide +kernel

private def box27919_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram32_left.bind (run row27919Orientation.signs 6 0x854153415471437182713271))).map Grid.toRows)
private def box27919_8_gram33_run0 : Option (Grid 12) := box27919_8_gram33_run0Rows.map Grid.ofRows
private theorem box27919_8_gram33_run0_eq : (box27919_8_gram32_left.bind (run row27919Orientation.signs 6 0x854153415471437182713271)) = box27919_8_gram33_run0 := by decide +kernel

private theorem box27919_8_gram33_run : box27919_8_gram32_left.bind (run row27919Orientation.signs 6 0x854153415471437182713271) = box27919_8_gram33_run0 :=
  box27919_8_gram33_run0_eq

private def box27919_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram33_run0 0 0 3 7 (56896366629870) false).map Grid.toRows)
private def box27919_8_gram33_left : Option (Grid 12) := box27919_8_gram33_leftRows.map Grid.ofRows
private theorem box27919_8_gram33_left_eq : splitChild? row27919Orientation.signs box27919_8_gram33_run0 0 0 3 7 (56896366629870) false = box27919_8_gram33_left := by decide +kernel

private def box27919_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram33_run0 0 0 3 7 (56896366629870) true).map Grid.toRows)
private def box27919_8_gram33_right : Option (Grid 12) := box27919_8_gram33_rightRows.map Grid.ofRows
private theorem box27919_8_gram33_right_eq : splitChild? row27919Orientation.signs box27919_8_gram33_run0 0 0 3 7 (56896366629870) true = box27919_8_gram33_right := by decide +kernel

private def box27919_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram33_left.bind (run row27919Orientation.signs 32 0xa592a53295323271213092a532a5a395a574a593a352a790a590a740a062a031a395a574a174a2539253a5436052a7914031502121305287a395a174857382739173907350739753a543a791a54153413270a394a19491739753945343717031))).map Grid.toRows)
private def box27919_8_gram34_run0 : Option (Grid 12) := box27919_8_gram34_run0Rows.map Grid.ofRows
private theorem box27919_8_gram34_run0_eq : (box27919_8_gram33_left.bind (run row27919Orientation.signs 32 0xa592a53295323271213092a532a5a395a574a593a352a790a590a740a062a031a395a574a174a2539253a5436052a7914031502121305287a395a174857382739173907350739753a543a791a54153413270a394a19491739753945343717031)) = box27919_8_gram34_run0 := by decide +kernel

private def box27919_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram34_run0.bind (run row27919Orientation.signs 16 0xa592a53295323271213092a532a5a395a574a593a352a790a590a740a062a031))).map Grid.toRows)
private def box27919_8_gram34_run32 : Option (Grid 12) := box27919_8_gram34_run32Rows.map Grid.ofRows
private theorem box27919_8_gram34_run32_eq : (box27919_8_gram34_run0.bind (run row27919Orientation.signs 16 0xa592a53295323271213092a532a5a395a574a593a352a790a590a740a062a031)) = box27919_8_gram34_run32 := by decide +kernel

private theorem box27919_8_gram34_run : box27919_8_gram33_left.bind (run row27919Orientation.signs 48 0xa592a53295323271213092a532a5a395a574a593a352a790a590a740a062a031a395a574a174a2539253a5436052a7914031502121305287a395a174857382739173907350739753a543a791a54153413270a394a19491739753945343717031) = box27919_8_gram34_run32 :=
  run_from_eq row27919Orientation.signs 32 16 0xa592a53295323271213092a532a5a395a574a593a352a790a590a740a062a031a395a574a174a2539253a5436052a7914031502121305287a395a174857382739173907350739753a543a791a54153413270a394a19491739753945343717031 box27919_8_gram34_run0_eq (box27919_8_gram34_run32_eq)

def box27919_8_gram34 : Tree 12 := .close 48 0xa592a53295323271213092a532a5a395a574a593a352a790a590a740a062a031a395a574a174a2539253a5436052a7914031502121305287a395a174857382739173907350739753a543a791a54153413270a394a19491739753945343717031
private theorem box27919_8_gram34_checked : box27919_8_gram34.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram34_run (by decide +kernel)

private def box27919_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram33_right.bind (run row27919Orientation.signs 21 0xa541a19491523210925321303210528782732130321021303210a3948573917381739753945343713271))).map Grid.toRows)
private def box27919_8_gram35_run0 : Option (Grid 12) := box27919_8_gram35_run0Rows.map Grid.ofRows
private theorem box27919_8_gram35_run0_eq : (box27919_8_gram33_right.bind (run row27919Orientation.signs 21 0xa541a19491523210925321303210528782732130321021303210a3948573917381739753945343713271)) = box27919_8_gram35_run0 := by decide +kernel

private theorem box27919_8_gram35_run : box27919_8_gram33_right.bind (run row27919Orientation.signs 21 0xa541a19491523210925321303210528782732130321021303210a3948573917381739753945343713271) = box27919_8_gram35_run0 :=
  box27919_8_gram35_run0_eq

private def box27919_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram35_run0 0 0 1 7 (-108894364977537) false).map Grid.toRows)
private def box27919_8_gram35_left : Option (Grid 12) := box27919_8_gram35_leftRows.map Grid.ofRows
private theorem box27919_8_gram35_left_eq : splitChild? row27919Orientation.signs box27919_8_gram35_run0 0 0 1 7 (-108894364977537) false = box27919_8_gram35_left := by decide +kernel

private def box27919_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram35_run0 0 0 1 7 (-108894364977537) true).map Grid.toRows)
private def box27919_8_gram35_right : Option (Grid 12) := box27919_8_gram35_rightRows.map Grid.ofRows
private theorem box27919_8_gram35_right_eq : splitChild? row27919Orientation.signs box27919_8_gram35_run0 0 0 1 7 (-108894364977537) true = box27919_8_gram35_right := by decide +kernel

private def box27919_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram35_left.bind (run row27919Orientation.signs 32 0xa59395a2a562a352a53232105287a395a29592a485739253a54365b2b28142518541534121305287b175a394827381739453b781857184715471437182713271))).map Grid.toRows)
private def box27919_8_gram36_run0 : Option (Grid 12) := box27919_8_gram36_run0Rows.map Grid.ofRows
private theorem box27919_8_gram36_run0_eq : (box27919_8_gram35_left.bind (run row27919Orientation.signs 32 0xa59395a2a562a352a53232105287a395a29592a485739253a54365b2b28142518541534121305287b175a394827381739453b781857184715471437182713271)) = box27919_8_gram36_run0 := by decide +kernel

private theorem box27919_8_gram36_run : box27919_8_gram35_left.bind (run row27919Orientation.signs 32 0xa59395a2a562a352a53232105287a395a29592a485739253a54365b2b28142518541534121305287b175a394827381739453b781857184715471437182713271) = box27919_8_gram36_run0 :=
  box27919_8_gram36_run0_eq

def box27919_8_gram36 : Tree 12 := .close 32 0xa59395a2a562a352a53232105287a395a29592a485739253a54365b2b28142518541534121305287b175a394827381739453b781857184715471437182713271
private theorem box27919_8_gram36_checked : box27919_8_gram36.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram36_run (by decide +kernel)

private def box27919_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram35_right.bind (run row27919Orientation.signs 25 0x95a2a592a532a59092a5a395a2959073507397539253a053a543a06260525341a031a395a295a3945073a543547143717031))).map Grid.toRows)
private def box27919_8_gram37_run0 : Option (Grid 12) := box27919_8_gram37_run0Rows.map Grid.ofRows
private theorem box27919_8_gram37_run0_eq : (box27919_8_gram35_right.bind (run row27919Orientation.signs 25 0x95a2a592a532a59092a5a395a2959073507397539253a053a543a06260525341a031a395a295a3945073a543547143717031)) = box27919_8_gram37_run0 := by decide +kernel

private theorem box27919_8_gram37_run : box27919_8_gram35_right.bind (run row27919Orientation.signs 25 0x95a2a592a532a59092a5a395a2959073507397539253a053a543a06260525341a031a395a295a3945073a543547143717031) = box27919_8_gram37_run0 :=
  box27919_8_gram37_run0_eq

def box27919_8_gram37 : Tree 12 := .close 25 0x95a2a592a532a59092a5a395a2959073507397539253a053a543a06260525341a031a395a295a3945073a543547143717031
private theorem box27919_8_gram37_checked : box27919_8_gram37.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram37_run (by decide +kernel)

def box27919_8_gram35 : Tree 12 := .split 21 0xa541a19491523210925321303210528782732130321021303210a3948573917381739753945343713271 1 7 (-108894364977537) box27919_8_gram36 box27919_8_gram37
private theorem box27919_8_gram35_checked : box27919_8_gram35.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram35_run box27919_8_gram35_left_eq box27919_8_gram35_right_eq box27919_8_gram36_checked box27919_8_gram37_checked

def box27919_8_gram33 : Tree 12 := .split 6 0x854153415471437182713271 3 7 (56896366629870) box27919_8_gram34 box27919_8_gram35
private theorem box27919_8_gram33_checked : box27919_8_gram33.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram33_run box27919_8_gram33_left_eq box27919_8_gram33_right_eq box27919_8_gram34_checked box27919_8_gram35_checked

private def box27919_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram32_right.bind (run row27919Orientation.signs 4 0x8541534154714371))).map Grid.toRows)
private def box27919_8_gram38_run0 : Option (Grid 12) := box27919_8_gram38_run0Rows.map Grid.ofRows
private theorem box27919_8_gram38_run0_eq : (box27919_8_gram32_right.bind (run row27919Orientation.signs 4 0x8541534154714371)) = box27919_8_gram38_run0 := by decide +kernel

private theorem box27919_8_gram38_run : box27919_8_gram32_right.bind (run row27919Orientation.signs 4 0x8541534154714371) = box27919_8_gram38_run0 :=
  box27919_8_gram38_run0_eq

private def box27919_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram38_run0 0 0 3 7 (56896366629870) false).map Grid.toRows)
private def box27919_8_gram38_left : Option (Grid 12) := box27919_8_gram38_leftRows.map Grid.ofRows
private theorem box27919_8_gram38_left_eq : splitChild? row27919Orientation.signs box27919_8_gram38_run0 0 0 3 7 (56896366629870) false = box27919_8_gram38_left := by decide +kernel

private def box27919_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram38_run0 0 0 3 7 (56896366629870) true).map Grid.toRows)
private def box27919_8_gram38_right : Option (Grid 12) := box27919_8_gram38_rightRows.map Grid.ofRows
private theorem box27919_8_gram38_right_eq : splitChild? row27919Orientation.signs box27919_8_gram38_run0 0 0 3 7 (56896366629870) true = box27919_8_gram38_right := by decide +kernel

private def box27919_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram38_left.bind (run row27919Orientation.signs 28 0x312021a992a532a5a395a574a174a793a593a2539253a352a395a574a791a174527391739753a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_8_gram39_run0 : Option (Grid 12) := box27919_8_gram39_run0Rows.map Grid.ofRows
private theorem box27919_8_gram39_run0_eq : (box27919_8_gram38_left.bind (run row27919Orientation.signs 28 0x312021a992a532a5a395a574a174a793a593a2539253a352a395a574a791a174527391739753a79153413270a19491739753945343717031)) = box27919_8_gram39_run0 := by decide +kernel

private theorem box27919_8_gram39_run : box27919_8_gram38_left.bind (run row27919Orientation.signs 28 0x312021a992a532a5a395a574a174a793a593a2539253a352a395a574a791a174527391739753a79153413270a19491739753945343717031) = box27919_8_gram39_run0 :=
  box27919_8_gram39_run0_eq

def box27919_8_gram39 : Tree 12 := .close 28 0x312021a992a532a5a395a574a174a793a593a2539253a352a395a574a791a174527391739753a79153413270a19491739753945343717031
private theorem box27919_8_gram39_checked : box27919_8_gram39.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram39_run (by decide +kernel)

private def box27919_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram38_right.bind (run row27919Orientation.signs 12 0xa574a791a194857382739173975394535341327043717031))).map Grid.toRows)
private def box27919_8_gram40_run0 : Option (Grid 12) := box27919_8_gram40_run0Rows.map Grid.ofRows
private theorem box27919_8_gram40_run0_eq : (box27919_8_gram38_right.bind (run row27919Orientation.signs 12 0xa574a791a194857382739173975394535341327043717031)) = box27919_8_gram40_run0 := by decide +kernel

private theorem box27919_8_gram40_run : box27919_8_gram38_right.bind (run row27919Orientation.signs 12 0xa574a791a194857382739173975394535341327043717031) = box27919_8_gram40_run0 :=
  box27919_8_gram40_run0_eq

private def box27919_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram40_run0 0 0 1 7 (-97339254233611) false).map Grid.toRows)
private def box27919_8_gram40_left : Option (Grid 12) := box27919_8_gram40_leftRows.map Grid.ofRows
private theorem box27919_8_gram40_left_eq : splitChild? row27919Orientation.signs box27919_8_gram40_run0 0 0 1 7 (-97339254233611) false = box27919_8_gram40_left := by decide +kernel

private def box27919_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram40_run0 0 0 1 7 (-97339254233611) true).map Grid.toRows)
private def box27919_8_gram40_right : Option (Grid 12) := box27919_8_gram40_rightRows.map Grid.ofRows
private theorem box27919_8_gram40_right_eq : splitChild? row27919Orientation.signs box27919_8_gram40_run0 0 0 1 7 (-97339254233611) true = box27919_8_gram40_right := by decide +kernel

private def box27919_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram40_left.bind (run row27919Orientation.signs 21 0xa95395a2a592a352a53292a5a395a2539253a543534132705287a395a3949453a5435471437182717031))).map Grid.toRows)
private def box27919_8_gram41_run0 : Option (Grid 12) := box27919_8_gram41_run0Rows.map Grid.ofRows
private theorem box27919_8_gram41_run0_eq : (box27919_8_gram40_left.bind (run row27919Orientation.signs 21 0xa95395a2a592a352a53292a5a395a2539253a543534132705287a395a3949453a5435471437182717031)) = box27919_8_gram41_run0 := by decide +kernel

private theorem box27919_8_gram41_run : box27919_8_gram40_left.bind (run row27919Orientation.signs 21 0xa95395a2a592a352a53292a5a395a2539253a543534132705287a395a3949453a5435471437182717031) = box27919_8_gram41_run0 :=
  box27919_8_gram41_run0_eq

def box27919_8_gram41 : Tree 12 := .close 21 0xa95395a2a592a352a53292a5a395a2539253a543534132705287a395a3949453a5435471437182717031
private theorem box27919_8_gram41_checked : box27919_8_gram41.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box27919_8_gram41_run (by decide +kernel)

private def box27919_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram40_right.bind (run row27919Orientation.signs 18 0x52a992a5a593a2539253a543a352534132705287a395a394a5749453a543547143717031))).map Grid.toRows)
private def box27919_8_gram42_run0 : Option (Grid 12) := box27919_8_gram42_run0Rows.map Grid.ofRows
private theorem box27919_8_gram42_run0_eq : (box27919_8_gram40_right.bind (run row27919Orientation.signs 18 0x52a992a5a593a2539253a543a352534132705287a395a394a5749453a543547143717031)) = box27919_8_gram42_run0 := by decide +kernel

private theorem box27919_8_gram42_run : box27919_8_gram40_right.bind (run row27919Orientation.signs 18 0x52a992a5a593a2539253a543a352534132705287a395a394a5749453a543547143717031) = box27919_8_gram42_run0 :=
  box27919_8_gram42_run0_eq

def box27919_8_gram42 : Tree 12 := .close 18 0x52a992a5a593a2539253a543a352534132705287a395a394a5749453a543547143717031
private theorem box27919_8_gram42_checked : box27919_8_gram42.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box27919_8_gram42_run (by decide +kernel)

def box27919_8_gram40 : Tree 12 := .split 12 0xa574a791a194857382739173975394535341327043717031 1 7 (-97339254233611) box27919_8_gram41 box27919_8_gram42
private theorem box27919_8_gram40_checked : box27919_8_gram40.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram40_run box27919_8_gram40_left_eq box27919_8_gram40_right_eq box27919_8_gram41_checked box27919_8_gram42_checked

def box27919_8_gram38 : Tree 12 := .split 4 0x8541534154714371 3 7 (56896366629870) box27919_8_gram39 box27919_8_gram40
private theorem box27919_8_gram38_checked : box27919_8_gram38.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram38_run box27919_8_gram38_left_eq box27919_8_gram38_right_eq box27919_8_gram39_checked box27919_8_gram40_checked

def box27919_8_gram32 : Tree 12 := .split 2 0x43755371 1 7 (-103116809605574) box27919_8_gram33 box27919_8_gram38
private theorem box27919_8_gram32_checked : box27919_8_gram32.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box27919_8_gram32_run box27919_8_gram32_left_eq box27919_8_gram32_right_eq box27919_8_gram33_checked box27919_8_gram38_checked

def box27919_8_gram24 : Tree 12 := .split 2 0x54718271 3 7 (45341255885944) box27919_8_gram25 box27919_8_gram32
theorem box27919_8_gram24_checked : box27919_8_gram24.checkToFrom row27919Orientation.signs (fun _ => false) box27919_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box27919_8_gram24_run box27919_8_gram24_left_eq box27919_8_gram24_right_eq box27919_8_gram25_checked box27919_8_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
