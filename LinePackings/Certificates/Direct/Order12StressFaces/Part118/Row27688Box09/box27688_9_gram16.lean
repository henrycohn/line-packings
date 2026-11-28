module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box09.Bounds

/-! # Gram checks for row 27688 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram0_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_9_gram16_run0 : Option (Grid 12) := box27688_9_gram16_run0Rows.map Grid.ofRows
private theorem box27688_9_gram16_run0_eq : (box27688_9_gram0_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_9_gram16_run0 := by decide +kernel

private theorem box27688_9_gram16_run : box27688_9_gram0_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_9_gram16_run0 :=
  box27688_9_gram16_run0_eq

private def box27688_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram16_run0 0 0 3 7 (99932984032999) false).map Grid.toRows)
private def box27688_9_gram16_left : Option (Grid 12) := box27688_9_gram16_leftRows.map Grid.ofRows
private theorem box27688_9_gram16_left_eq : splitChild? row27688Orientation.signs box27688_9_gram16_run0 0 0 3 7 (99932984032999) false = box27688_9_gram16_left := by decide +kernel

private def box27688_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram16_run0 0 0 3 7 (99932984032999) true).map Grid.toRows)
private def box27688_9_gram16_right : Option (Grid 12) := box27688_9_gram16_rightRows.map Grid.ofRows
private theorem box27688_9_gram16_right_eq : splitChild? row27688Orientation.signs box27688_9_gram16_run0 0 0 3 7 (99932984032999) true = box27688_9_gram16_right := by decide +kernel

private theorem box27688_9_gram17_run : box27688_9_gram16_left.bind (run row27688Orientation.signs 0 0x0) = box27688_9_gram16_left :=
  run_from_zero row27688Orientation.signs 0 box27688_9_gram16_left

private def box27688_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram16_left 0 0 1 7 (-69094882116934) false).map Grid.toRows)
private def box27688_9_gram17_left : Option (Grid 12) := box27688_9_gram17_leftRows.map Grid.ofRows
private theorem box27688_9_gram17_left_eq : splitChild? row27688Orientation.signs box27688_9_gram16_left 0 0 1 7 (-69094882116934) false = box27688_9_gram17_left := by decide +kernel

private def box27688_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram16_left 0 0 1 7 (-69094882116934) true).map Grid.toRows)
private def box27688_9_gram17_right : Option (Grid 12) := box27688_9_gram17_rightRows.map Grid.ofRows
private theorem box27688_9_gram17_right_eq : splitChild? row27688Orientation.signs box27688_9_gram16_left 0 0 1 7 (-69094882116934) true = box27688_9_gram17_right := by decide +kernel

private theorem box27688_9_gram18_run : box27688_9_gram17_left.bind (run row27688Orientation.signs 0 0x0) = box27688_9_gram17_left :=
  run_from_zero row27688Orientation.signs 0 box27688_9_gram17_left

private def box27688_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram17_left 0 0 3 7 (61625195447456) false).map Grid.toRows)
private def box27688_9_gram18_left : Option (Grid 12) := box27688_9_gram18_leftRows.map Grid.ofRows
private theorem box27688_9_gram18_left_eq : splitChild? row27688Orientation.signs box27688_9_gram17_left 0 0 3 7 (61625195447456) false = box27688_9_gram18_left := by decide +kernel

private def box27688_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram17_left 0 0 3 7 (61625195447456) true).map Grid.toRows)
private def box27688_9_gram18_right : Option (Grid 12) := box27688_9_gram18_rightRows.map Grid.ofRows
private theorem box27688_9_gram18_right_eq : splitChild? row27688Orientation.signs box27688_9_gram17_left 0 0 3 7 (61625195447456) true = box27688_9_gram18_right := by decide +kernel

private theorem box27688_9_gram19_run : box27688_9_gram18_left.bind (run row27688Orientation.signs 0 0x0) = box27688_9_gram18_left :=
  run_from_zero row27688Orientation.signs 0 box27688_9_gram18_left

private def box27688_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram18_left 0 0 1 7 (-91983619744444) false).map Grid.toRows)
private def box27688_9_gram19_left : Option (Grid 12) := box27688_9_gram19_leftRows.map Grid.ofRows
private theorem box27688_9_gram19_left_eq : splitChild? row27688Orientation.signs box27688_9_gram18_left 0 0 1 7 (-91983619744444) false = box27688_9_gram19_left := by decide +kernel

private def box27688_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram18_left 0 0 1 7 (-91983619744444) true).map Grid.toRows)
private def box27688_9_gram19_right : Option (Grid 12) := box27688_9_gram19_rightRows.map Grid.ofRows
private theorem box27688_9_gram19_right_eq : splitChild? row27688Orientation.signs box27688_9_gram18_left 0 0 1 7 (-91983619744444) true = box27688_9_gram19_right := by decide +kernel

private theorem box27688_9_gram20_run : box27688_9_gram19_left.bind (run row27688Orientation.signs 0 0x0) = box27688_9_gram19_left :=
  run_from_zero row27688Orientation.signs 0 box27688_9_gram19_left

private def box27688_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram19_left 0 0 3 7 (42471301154685) false).map Grid.toRows)
private def box27688_9_gram20_left : Option (Grid 12) := box27688_9_gram20_leftRows.map Grid.ofRows
private theorem box27688_9_gram20_left_eq : splitChild? row27688Orientation.signs box27688_9_gram19_left 0 0 3 7 (42471301154685) false = box27688_9_gram20_left := by decide +kernel

private def box27688_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram19_left 0 0 3 7 (42471301154685) true).map Grid.toRows)
private def box27688_9_gram20_right : Option (Grid 12) := box27688_9_gram20_rightRows.map Grid.ofRows
private theorem box27688_9_gram20_right_eq : splitChild? row27688Orientation.signs box27688_9_gram19_left 0 0 3 7 (42471301154685) true = box27688_9_gram20_right := by decide +kernel

private def box27688_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram20_left.bind (run row27688Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27688_9_gram21_run0 : Option (Grid 12) := box27688_9_gram21_run0Rows.map Grid.ofRows
private theorem box27688_9_gram21_run0_eq : (box27688_9_gram20_left.bind (run row27688Orientation.signs 1 0xa387)) = box27688_9_gram21_run0 := by decide +kernel

private theorem box27688_9_gram21_run : box27688_9_gram20_left.bind (run row27688Orientation.signs 1 0xa387) = box27688_9_gram21_run0 :=
  box27688_9_gram21_run0_eq

private def box27688_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram21_run0 0 0 1 7 (-103427988558199) false).map Grid.toRows)
private def box27688_9_gram21_left : Option (Grid 12) := box27688_9_gram21_leftRows.map Grid.ofRows
private theorem box27688_9_gram21_left_eq : splitChild? row27688Orientation.signs box27688_9_gram21_run0 0 0 1 7 (-103427988558199) false = box27688_9_gram21_left := by decide +kernel

private def box27688_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram21_run0 0 0 1 7 (-103427988558199) true).map Grid.toRows)
private def box27688_9_gram21_right : Option (Grid 12) := box27688_9_gram21_rightRows.map Grid.ofRows
private theorem box27688_9_gram21_right_eq : splitChild? row27688Orientation.signs box27688_9_gram21_run0 0 0 1 7 (-103427988558199) true = box27688_9_gram21_right := by decide +kernel

private def box27688_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram21_left.bind (run row27688Orientation.signs 8 0xb1939173b39797404031437182717031))).map Grid.toRows)
private def box27688_9_gram22_run0 : Option (Grid 12) := box27688_9_gram22_run0Rows.map Grid.ofRows
private theorem box27688_9_gram22_run0_eq : (box27688_9_gram21_left.bind (run row27688Orientation.signs 8 0xb1939173b39797404031437182717031)) = box27688_9_gram22_run0 := by decide +kernel

private theorem box27688_9_gram22_run : box27688_9_gram21_left.bind (run row27688Orientation.signs 8 0xb1939173b39797404031437182717031) = box27688_9_gram22_run0 :=
  box27688_9_gram22_run0_eq

private def box27688_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram22_run0 0 0 3 7 (32894354008299) false).map Grid.toRows)
private def box27688_9_gram22_left : Option (Grid 12) := box27688_9_gram22_leftRows.map Grid.ofRows
private theorem box27688_9_gram22_left_eq : splitChild? row27688Orientation.signs box27688_9_gram22_run0 0 0 3 7 (32894354008299) false = box27688_9_gram22_left := by decide +kernel

private def box27688_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram22_run0 0 0 3 7 (32894354008299) true).map Grid.toRows)
private def box27688_9_gram22_right : Option (Grid 12) := box27688_9_gram22_rightRows.map Grid.ofRows
private theorem box27688_9_gram22_right_eq : splitChild? row27688Orientation.signs box27688_9_gram22_run0 0 0 3 7 (32894354008299) true = box27688_9_gram22_right := by decide +kernel

private def box27688_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram22_left.bind (run row27688Orientation.signs 25 0xa152a25152b6b276b573b273527376b27532b371b39752b6b1a575a3b573b273b173a173217332709740b397a38790737031))).map Grid.toRows)
private def box27688_9_gram23_run0 : Option (Grid 12) := box27688_9_gram23_run0Rows.map Grid.ofRows
private theorem box27688_9_gram23_run0_eq : (box27688_9_gram22_left.bind (run row27688Orientation.signs 25 0xa152a25152b6b276b573b273527376b27532b371b39752b6b1a575a3b573b273b173a173217332709740b397a38790737031)) = box27688_9_gram23_run0 := by decide +kernel

private theorem box27688_9_gram23_run : box27688_9_gram22_left.bind (run row27688Orientation.signs 25 0xa152a25152b6b276b573b273527376b27532b371b39752b6b1a575a3b573b273b173a173217332709740b397a38790737031) = box27688_9_gram23_run0 :=
  box27688_9_gram23_run0_eq

def box27688_9_gram23 : Tree 12 := .close 25 0xa152a25152b6b276b573b273527376b27532b371b39752b6b1a575a3b573b273b173a173217332709740b397a38790737031
private theorem box27688_9_gram23_checked : box27688_9_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box27688_9_gram23_run (by decide +kernel)

private def box27688_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram22_right.bind (run row27688Orientation.signs 20 0x70527532503153bab397528752b6b5a375a3b573b273827332709740a38750838073327175317031))).map Grid.toRows)
private def box27688_9_gram24_run0 : Option (Grid 12) := box27688_9_gram24_run0Rows.map Grid.ofRows
private theorem box27688_9_gram24_run0_eq : (box27688_9_gram22_right.bind (run row27688Orientation.signs 20 0x70527532503153bab397528752b6b5a375a3b573b273827332709740a38750838073327175317031)) = box27688_9_gram24_run0 := by decide +kernel

private theorem box27688_9_gram24_run : box27688_9_gram22_right.bind (run row27688Orientation.signs 20 0x70527532503153bab397528752b6b5a375a3b573b273827332709740a38750838073327175317031) = box27688_9_gram24_run0 :=
  box27688_9_gram24_run0_eq

def box27688_9_gram24 : Tree 12 := .close 20 0x70527532503153bab397528752b6b5a375a3b573b273827332709740a38750838073327175317031
private theorem box27688_9_gram24_checked : box27688_9_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram24_run (by decide +kernel)

def box27688_9_gram22 : Tree 12 := .split 8 0xb1939173b39797404031437182717031 3 7 (32894354008299) box27688_9_gram23 box27688_9_gram24
private theorem box27688_9_gram22_checked : box27688_9_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram22_run box27688_9_gram22_left_eq box27688_9_gram22_right_eq box27688_9_gram23_checked box27688_9_gram24_checked

private def box27688_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram21_right.bind (run row27688Orientation.signs 5 0x97404031437175417031))).map Grid.toRows)
private def box27688_9_gram25_run0 : Option (Grid 12) := box27688_9_gram25_run0Rows.map Grid.ofRows
private theorem box27688_9_gram25_run0_eq : (box27688_9_gram21_right.bind (run row27688Orientation.signs 5 0x97404031437175417031)) = box27688_9_gram25_run0 := by decide +kernel

private theorem box27688_9_gram25_run : box27688_9_gram21_right.bind (run row27688Orientation.signs 5 0x97404031437175417031) = box27688_9_gram25_run0 :=
  box27688_9_gram25_run0_eq

private def box27688_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram25_run0 0 0 3 7 (32894354008299) false).map Grid.toRows)
private def box27688_9_gram25_left : Option (Grid 12) := box27688_9_gram25_leftRows.map Grid.ofRows
private theorem box27688_9_gram25_left_eq : splitChild? row27688Orientation.signs box27688_9_gram25_run0 0 0 3 7 (32894354008299) false = box27688_9_gram25_left := by decide +kernel

private def box27688_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram25_run0 0 0 3 7 (32894354008299) true).map Grid.toRows)
private def box27688_9_gram25_right : Option (Grid 12) := box27688_9_gram25_rightRows.map Grid.ofRows
private theorem box27688_9_gram25_right_eq : splitChild? row27688Orientation.signs box27688_9_gram25_run0 0 0 3 7 (32894354008299) true = box27688_9_gram25_right := by decide +kernel

private def box27688_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram25_left.bind (run row27688Orientation.signs 26 0x7321321021a552b6b573b273b371b397a287b1a575a3b193b5738273a173217332709740a387a187b37575a39073914343717031))).map Grid.toRows)
private def box27688_9_gram26_run0 : Option (Grid 12) := box27688_9_gram26_run0Rows.map Grid.ofRows
private theorem box27688_9_gram26_run0_eq : (box27688_9_gram25_left.bind (run row27688Orientation.signs 26 0x7321321021a552b6b573b273b371b397a287b1a575a3b193b5738273a173217332709740a387a187b37575a39073914343717031)) = box27688_9_gram26_run0 := by decide +kernel

private theorem box27688_9_gram26_run : box27688_9_gram25_left.bind (run row27688Orientation.signs 26 0x7321321021a552b6b573b273b371b397a287b1a575a3b193b5738273a173217332709740a387a187b37575a39073914343717031) = box27688_9_gram26_run0 :=
  box27688_9_gram26_run0_eq

def box27688_9_gram26 : Tree 12 := .close 26 0x7321321021a552b6b573b273b371b397a287b1a575a3b193b5738273a173217332709740a387a187b37575a39073914343717031
private theorem box27688_9_gram26_checked : box27688_9_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box27688_9_gram26_run (by decide +kernel)

private def box27688_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram25_right.bind (run row27688Orientation.signs 12 0x52b6b573b2735273b39775a397404031a387437170313270))).map Grid.toRows)
private def box27688_9_gram27_run0 : Option (Grid 12) := box27688_9_gram27_run0Rows.map Grid.ofRows
private theorem box27688_9_gram27_run0_eq : (box27688_9_gram25_right.bind (run row27688Orientation.signs 12 0x52b6b573b2735273b39775a397404031a387437170313270)) = box27688_9_gram27_run0 := by decide +kernel

private theorem box27688_9_gram27_run : box27688_9_gram25_right.bind (run row27688Orientation.signs 12 0x52b6b573b2735273b39775a397404031a387437170313270) = box27688_9_gram27_run0 :=
  box27688_9_gram27_run0_eq

def box27688_9_gram27 : Tree 12 := .close 12 0x52b6b573b2735273b39775a397404031a387437170313270
private theorem box27688_9_gram27_checked : box27688_9_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram27_run (by decide +kernel)

def box27688_9_gram25 : Tree 12 := .split 5 0x97404031437175417031 3 7 (32894354008299) box27688_9_gram26 box27688_9_gram27
private theorem box27688_9_gram25_checked : box27688_9_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box27688_9_gram25_run box27688_9_gram25_left_eq box27688_9_gram25_right_eq box27688_9_gram26_checked box27688_9_gram27_checked

def box27688_9_gram21 : Tree 12 := .split 1 0xa387 1 7 (-103427988558199) box27688_9_gram22 box27688_9_gram25
private theorem box27688_9_gram21_checked : box27688_9_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram21_run box27688_9_gram21_left_eq box27688_9_gram21_right_eq box27688_9_gram22_checked box27688_9_gram25_checked

private def box27688_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram20_right.bind (run row27688Orientation.signs 10 0xb3a575a35371b3a9b5a775a3a973a38750838073))).map Grid.toRows)
private def box27688_9_gram28_run0 : Option (Grid 12) := box27688_9_gram28_run0Rows.map Grid.ofRows
private theorem box27688_9_gram28_run0_eq : (box27688_9_gram20_right.bind (run row27688Orientation.signs 10 0xb3a575a35371b3a9b5a775a3a973a38750838073)) = box27688_9_gram28_run0 := by decide +kernel

private theorem box27688_9_gram28_run : box27688_9_gram20_right.bind (run row27688Orientation.signs 10 0xb3a575a35371b3a9b5a775a3a973a38750838073) = box27688_9_gram28_run0 :=
  box27688_9_gram28_run0_eq

private def box27688_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram28_run0 0 0 1 7 (-103427988558199) false).map Grid.toRows)
private def box27688_9_gram28_left : Option (Grid 12) := box27688_9_gram28_leftRows.map Grid.ofRows
private theorem box27688_9_gram28_left_eq : splitChild? row27688Orientation.signs box27688_9_gram28_run0 0 0 1 7 (-103427988558199) false = box27688_9_gram28_left := by decide +kernel

private def box27688_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram28_run0 0 0 1 7 (-103427988558199) true).map Grid.toRows)
private def box27688_9_gram28_right : Option (Grid 12) := box27688_9_gram28_rightRows.map Grid.ofRows
private theorem box27688_9_gram28_right_eq : splitChild? row27688Orientation.signs box27688_9_gram28_run0 0 0 1 7 (-103427988558199) true = box27688_9_gram28_right := by decide +kernel

private def box27688_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram28_left.bind (run row27688Orientation.signs 15 0x7541543143b975a885a7b3a5b475a37575a3b57385735471537173517531))).map Grid.toRows)
private def box27688_9_gram29_run0 : Option (Grid 12) := box27688_9_gram29_run0Rows.map Grid.ofRows
private theorem box27688_9_gram29_run0_eq : (box27688_9_gram28_left.bind (run row27688Orientation.signs 15 0x7541543143b975a885a7b3a5b475a37575a3b57385735471537173517531)) = box27688_9_gram29_run0 := by decide +kernel

private theorem box27688_9_gram29_run : box27688_9_gram28_left.bind (run row27688Orientation.signs 15 0x7541543143b975a885a7b3a5b475a37575a3b57385735471537173517531) = box27688_9_gram29_run0 :=
  box27688_9_gram29_run0_eq

def box27688_9_gram29 : Tree 12 := .close 15 0x7541543143b975a885a7b3a5b475a37575a3b57385735471537173517531
private theorem box27688_9_gram29_checked : box27688_9_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box27688_9_gram29_run (by decide +kernel)

private def box27688_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram28_right.bind (run row27688Orientation.signs 9 0xb397b3a59740705150314031537143717031))).map Grid.toRows)
private def box27688_9_gram30_run0 : Option (Grid 12) := box27688_9_gram30_run0Rows.map Grid.ofRows
private theorem box27688_9_gram30_run0_eq : (box27688_9_gram28_right.bind (run row27688Orientation.signs 9 0xb397b3a59740705150314031537143717031)) = box27688_9_gram30_run0 := by decide +kernel

private theorem box27688_9_gram30_run : box27688_9_gram28_right.bind (run row27688Orientation.signs 9 0xb397b3a59740705150314031537143717031) = box27688_9_gram30_run0 :=
  box27688_9_gram30_run0_eq

private def box27688_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram30_run0 0 0 3 7 (52048248301070) false).map Grid.toRows)
private def box27688_9_gram30_left : Option (Grid 12) := box27688_9_gram30_leftRows.map Grid.ofRows
private theorem box27688_9_gram30_left_eq : splitChild? row27688Orientation.signs box27688_9_gram30_run0 0 0 3 7 (52048248301070) false = box27688_9_gram30_left := by decide +kernel

private def box27688_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram30_run0 0 0 3 7 (52048248301070) true).map Grid.toRows)
private def box27688_9_gram30_right : Option (Grid 12) := box27688_9_gram30_rightRows.map Grid.ofRows
private theorem box27688_9_gram30_right_eq : splitChild? row27688Orientation.signs box27688_9_gram30_run0 0 0 3 7 (52048248301070) true = box27688_9_gram30_right := by decide +kernel

private def box27688_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram30_left.bind (run row27688Orientation.signs 7 0x735252b675a3b573b27352733270))).map Grid.toRows)
private def box27688_9_gram31_run0 : Option (Grid 12) := box27688_9_gram31_run0Rows.map Grid.ofRows
private theorem box27688_9_gram31_run0_eq : (box27688_9_gram30_left.bind (run row27688Orientation.signs 7 0x735252b675a3b573b27352733270)) = box27688_9_gram31_run0 := by decide +kernel

private theorem box27688_9_gram31_run : box27688_9_gram30_left.bind (run row27688Orientation.signs 7 0x735252b675a3b573b27352733270) = box27688_9_gram31_run0 :=
  box27688_9_gram31_run0_eq

def box27688_9_gram31 : Tree 12 := .close 7 0x735252b675a3b573b27352733270
private theorem box27688_9_gram31_checked : box27688_9_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box27688_9_gram31_run (by decide +kernel)

private def box27688_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram30_right.bind (run row27688Orientation.signs 20 0x753232513270215075a885a753a7a387528752b675a3b5738573b273827353713271705175313270))).map Grid.toRows)
private def box27688_9_gram32_run0 : Option (Grid 12) := box27688_9_gram32_run0Rows.map Grid.ofRows
private theorem box27688_9_gram32_run0_eq : (box27688_9_gram30_right.bind (run row27688Orientation.signs 20 0x753232513270215075a885a753a7a387528752b675a3b5738573b273827353713271705175313270)) = box27688_9_gram32_run0 := by decide +kernel

private theorem box27688_9_gram32_run : box27688_9_gram30_right.bind (run row27688Orientation.signs 20 0x753232513270215075a885a753a7a387528752b675a3b5738573b273827353713271705175313270) = box27688_9_gram32_run0 :=
  box27688_9_gram32_run0_eq

def box27688_9_gram32 : Tree 12 := .close 20 0x753232513270215075a885a753a7a387528752b675a3b5738573b273827353713271705175313270
private theorem box27688_9_gram32_checked : box27688_9_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram32_run (by decide +kernel)

def box27688_9_gram30 : Tree 12 := .split 9 0xb397b3a59740705150314031537143717031 3 7 (52048248301070) box27688_9_gram31 box27688_9_gram32
private theorem box27688_9_gram30_checked : box27688_9_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box27688_9_gram30_run box27688_9_gram30_left_eq box27688_9_gram30_right_eq box27688_9_gram31_checked box27688_9_gram32_checked

def box27688_9_gram28 : Tree 12 := .split 10 0xb3a575a35371b3a9b5a775a3a973a38750838073 1 7 (-103427988558199) box27688_9_gram29 box27688_9_gram30
private theorem box27688_9_gram28_checked : box27688_9_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27688_9_gram28_run box27688_9_gram28_left_eq box27688_9_gram28_right_eq box27688_9_gram29_checked box27688_9_gram30_checked

def box27688_9_gram20 : Tree 12 := .split 0 0x0 3 7 (42471301154685) box27688_9_gram21 box27688_9_gram28
private theorem box27688_9_gram20_checked : box27688_9_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram20_run box27688_9_gram20_left_eq box27688_9_gram20_right_eq box27688_9_gram21_checked box27688_9_gram28_checked

private def box27688_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram19_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_9_gram33_run0 : Option (Grid 12) := box27688_9_gram33_run0Rows.map Grid.ofRows
private theorem box27688_9_gram33_run0_eq : (box27688_9_gram19_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_9_gram33_run0 := by decide +kernel

private theorem box27688_9_gram33_run : box27688_9_gram19_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_9_gram33_run0 :=
  box27688_9_gram33_run0_eq

private def box27688_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram33_run0 0 0 3 7 (42471301154685) false).map Grid.toRows)
private def box27688_9_gram33_left : Option (Grid 12) := box27688_9_gram33_leftRows.map Grid.ofRows
private theorem box27688_9_gram33_left_eq : splitChild? row27688Orientation.signs box27688_9_gram33_run0 0 0 3 7 (42471301154685) false = box27688_9_gram33_left := by decide +kernel

private def box27688_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram33_run0 0 0 3 7 (42471301154685) true).map Grid.toRows)
private def box27688_9_gram33_right : Option (Grid 12) := box27688_9_gram33_rightRows.map Grid.ofRows
private theorem box27688_9_gram33_right_eq : splitChild? row27688Orientation.signs box27688_9_gram33_run0 0 0 3 7 (42471301154685) true = box27688_9_gram33_right := by decide +kernel

private def box27688_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram33_left.bind (run row27688Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27688_9_gram34_run0 : Option (Grid 12) := box27688_9_gram34_run0Rows.map Grid.ofRows
private theorem box27688_9_gram34_run0_eq : (box27688_9_gram33_left.bind (run row27688Orientation.signs 2 0x75a3a387)) = box27688_9_gram34_run0 := by decide +kernel

private theorem box27688_9_gram34_run : box27688_9_gram33_left.bind (run row27688Orientation.signs 2 0x75a3a387) = box27688_9_gram34_run0 :=
  box27688_9_gram34_run0_eq

private def box27688_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram34_run0 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27688_9_gram34_left : Option (Grid 12) := box27688_9_gram34_leftRows.map Grid.ofRows
private theorem box27688_9_gram34_left_eq : splitChild? row27688Orientation.signs box27688_9_gram34_run0 0 0 1 7 (-80539250930689) false = box27688_9_gram34_left := by decide +kernel

private def box27688_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram34_run0 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27688_9_gram34_right : Option (Grid 12) := box27688_9_gram34_rightRows.map Grid.ofRows
private theorem box27688_9_gram34_right_eq : splitChild? row27688Orientation.signs box27688_9_gram34_run0 0 0 1 7 (-80539250930689) true = box27688_9_gram34_right := by decide +kernel

private def box27688_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram34_left.bind (run row27688Orientation.signs 2 0xb0727031))).map Grid.toRows)
private def box27688_9_gram35_run0 : Option (Grid 12) := box27688_9_gram35_run0Rows.map Grid.ofRows
private theorem box27688_9_gram35_run0_eq : (box27688_9_gram34_left.bind (run row27688Orientation.signs 2 0xb0727031)) = box27688_9_gram35_run0 := by decide +kernel

private theorem box27688_9_gram35_run : box27688_9_gram34_left.bind (run row27688Orientation.signs 2 0xb0727031) = box27688_9_gram35_run0 :=
  box27688_9_gram35_run0_eq

private def box27688_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram35_run0 0 0 3 7 (32894354008299) false).map Grid.toRows)
private def box27688_9_gram35_left : Option (Grid 12) := box27688_9_gram35_leftRows.map Grid.ofRows
private theorem box27688_9_gram35_left_eq : splitChild? row27688Orientation.signs box27688_9_gram35_run0 0 0 3 7 (32894354008299) false = box27688_9_gram35_left := by decide +kernel

private def box27688_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram35_run0 0 0 3 7 (32894354008299) true).map Grid.toRows)
private def box27688_9_gram35_right : Option (Grid 12) := box27688_9_gram35_rightRows.map Grid.ofRows
private theorem box27688_9_gram35_right_eq : splitChild? row27688Orientation.signs box27688_9_gram35_run0 0 0 3 7 (32894354008299) true = box27688_9_gram35_right := by decide +kernel

private def box27688_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram35_left.bind (run row27688Orientation.signs 9 0xb173b371b1a5a1734031a387a187b5734371))).map Grid.toRows)
private def box27688_9_gram36_run0 : Option (Grid 12) := box27688_9_gram36_run0Rows.map Grid.ofRows
private theorem box27688_9_gram36_run0_eq : (box27688_9_gram35_left.bind (run row27688Orientation.signs 9 0xb173b371b1a5a1734031a387a187b5734371)) = box27688_9_gram36_run0 := by decide +kernel

private theorem box27688_9_gram36_run : box27688_9_gram35_left.bind (run row27688Orientation.signs 9 0xb173b371b1a5a1734031a387a187b5734371) = box27688_9_gram36_run0 :=
  box27688_9_gram36_run0_eq

private def box27688_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram36_run0 0 0 1 7 (-86261435337567) false).map Grid.toRows)
private def box27688_9_gram36_left : Option (Grid 12) := box27688_9_gram36_leftRows.map Grid.ofRows
private theorem box27688_9_gram36_left_eq : splitChild? row27688Orientation.signs box27688_9_gram36_run0 0 0 1 7 (-86261435337567) false = box27688_9_gram36_left := by decide +kernel

private def box27688_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram36_run0 0 0 1 7 (-86261435337567) true).map Grid.toRows)
private def box27688_9_gram36_right : Option (Grid 12) := box27688_9_gram36_rightRows.map Grid.ofRows
private theorem box27688_9_gram36_right_eq : splitChild? row27688Orientation.signs box27688_9_gram36_run0 0 0 1 7 (-86261435337567) true = box27688_9_gram36_right := by decide +kernel

private def box27688_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram36_left.bind (run row27688Orientation.signs 23 0xa25152b6b573b27352735371b397a2878273217375a19741327097409140a187b394b49391439043b37143717031))).map Grid.toRows)
private def box27688_9_gram37_run0 : Option (Grid 12) := box27688_9_gram37_run0Rows.map Grid.ofRows
private theorem box27688_9_gram37_run0_eq : (box27688_9_gram36_left.bind (run row27688Orientation.signs 23 0xa25152b6b573b27352735371b397a2878273217375a19741327097409140a187b394b49391439043b37143717031)) = box27688_9_gram37_run0 := by decide +kernel

private theorem box27688_9_gram37_run : box27688_9_gram36_left.bind (run row27688Orientation.signs 23 0xa25152b6b573b27352735371b397a2878273217375a19741327097409140a187b394b49391439043b37143717031) = box27688_9_gram37_run0 :=
  box27688_9_gram37_run0_eq

def box27688_9_gram37 : Tree 12 := .close 23 0xa25152b6b573b27352735371b397a2878273217375a19741327097409140a187b394b49391439043b37143717031
private theorem box27688_9_gram37_checked : box27688_9_gram37.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box27688_9_gram37_run (by decide +kernel)

private def box27688_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram36_right.bind (run row27688Orientation.signs 23 0xa152a25152b6b573b27352735371b397a287b39482732173b49032709740a187b493b07390437581b37143717031))).map Grid.toRows)
private def box27688_9_gram38_run0 : Option (Grid 12) := box27688_9_gram38_run0Rows.map Grid.ofRows
private theorem box27688_9_gram38_run0_eq : (box27688_9_gram36_right.bind (run row27688Orientation.signs 23 0xa152a25152b6b573b27352735371b397a287b39482732173b49032709740a187b493b07390437581b37143717031)) = box27688_9_gram38_run0 := by decide +kernel

private theorem box27688_9_gram38_run : box27688_9_gram36_right.bind (run row27688Orientation.signs 23 0xa152a25152b6b573b27352735371b397a287b39482732173b49032709740a187b493b07390437581b37143717031) = box27688_9_gram38_run0 :=
  box27688_9_gram38_run0_eq

def box27688_9_gram38 : Tree 12 := .close 23 0xa152a25152b6b573b27352735371b397a287b39482732173b49032709740a187b493b07390437581b37143717031
private theorem box27688_9_gram38_checked : box27688_9_gram38.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram38_run (by decide +kernel)

def box27688_9_gram36 : Tree 12 := .split 9 0xb173b371b1a5a1734031a387a187b5734371 1 7 (-86261435337567) box27688_9_gram37 box27688_9_gram38
private theorem box27688_9_gram36_checked : box27688_9_gram36.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram36_run box27688_9_gram36_left_eq box27688_9_gram36_right_eq box27688_9_gram37_checked box27688_9_gram38_checked

private def box27688_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram35_right.bind (run row27688Orientation.signs 25 0x71535372753252b6b573b2735273b397b37575a3b573b3a95371a94075a3a4719740a173a07340313270a387a08743717031))).map Grid.toRows)
private def box27688_9_gram39_run0 : Option (Grid 12) := box27688_9_gram39_run0Rows.map Grid.ofRows
private theorem box27688_9_gram39_run0_eq : (box27688_9_gram35_right.bind (run row27688Orientation.signs 25 0x71535372753252b6b573b2735273b397b37575a3b573b3a95371a94075a3a4719740a173a07340313270a387a08743717031)) = box27688_9_gram39_run0 := by decide +kernel

private theorem box27688_9_gram39_run : box27688_9_gram35_right.bind (run row27688Orientation.signs 25 0x71535372753252b6b573b2735273b397b37575a3b573b3a95371a94075a3a4719740a173a07340313270a387a08743717031) = box27688_9_gram39_run0 :=
  box27688_9_gram39_run0_eq

def box27688_9_gram39 : Tree 12 := .close 25 0x71535372753252b6b573b2735273b397b37575a3b573b3a95371a94075a3a4719740a173a07340313270a387a08743717031
private theorem box27688_9_gram39_checked : box27688_9_gram39.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram39_run (by decide +kernel)

def box27688_9_gram35 : Tree 12 := .split 2 0xb0727031 3 7 (32894354008299) box27688_9_gram36 box27688_9_gram39
private theorem box27688_9_gram35_checked : box27688_9_gram35.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram35_run box27688_9_gram35_left_eq box27688_9_gram35_right_eq box27688_9_gram36_checked box27688_9_gram39_checked

private def box27688_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram34_right.bind (run row27688Orientation.signs 13 0xa940a0735371b3757581a4714031b0a7a187a087817343717031))).map Grid.toRows)
private def box27688_9_gram40_run0 : Option (Grid 12) := box27688_9_gram40_run0Rows.map Grid.ofRows
private theorem box27688_9_gram40_run0_eq : (box27688_9_gram34_right.bind (run row27688Orientation.signs 13 0xa940a0735371b3757581a4714031b0a7a187a087817343717031)) = box27688_9_gram40_run0 := by decide +kernel

private theorem box27688_9_gram40_run : box27688_9_gram34_right.bind (run row27688Orientation.signs 13 0xa940a0735371b3757581a4714031b0a7a187a087817343717031) = box27688_9_gram40_run0 :=
  box27688_9_gram40_run0_eq

private def box27688_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram40_run0 0 0 3 7 (32894354008299) false).map Grid.toRows)
private def box27688_9_gram40_left : Option (Grid 12) := box27688_9_gram40_leftRows.map Grid.ofRows
private theorem box27688_9_gram40_left_eq : splitChild? row27688Orientation.signs box27688_9_gram40_run0 0 0 3 7 (32894354008299) false = box27688_9_gram40_left := by decide +kernel

private def box27688_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram40_run0 0 0 3 7 (32894354008299) true).map Grid.toRows)
private def box27688_9_gram40_right : Option (Grid 12) := box27688_9_gram40_rightRows.map Grid.ofRows
private theorem box27688_9_gram40_right_eq : splitChild? row27688Orientation.signs box27688_9_gram40_run0 0 0 3 7 (32894354008299) true = box27688_9_gram40_right := by decide +kernel

private def box27688_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram40_left.bind (run row27688Orientation.signs 32 0x52b6b1a5b394b273b571b173b0737532b3715371b49052b6b1a5b394b2735273b173b0737532b571b3715371b49052b6b394b273b173b0737532b571b371b49052b6b1a5b394b273b173b073b571b371b490b1a5b394b573b173b073b490b394b073b371b490b1a5b573b173b073b371b1a5b394b173b490b073b571b371b1a55273b173a173b37140313270a387b1a5b493b573537143717031))).map Grid.toRows)
private def box27688_9_gram41_run0 : Option (Grid 12) := box27688_9_gram41_run0Rows.map Grid.ofRows
private theorem box27688_9_gram41_run0_eq : (box27688_9_gram40_left.bind (run row27688Orientation.signs 32 0x52b6b1a5b394b273b571b173b0737532b3715371b49052b6b1a5b394b2735273b173b0737532b571b3715371b49052b6b394b273b173b0737532b571b371b49052b6b1a5b394b273b173b073b571b371b490b1a5b394b573b173b073b490b394b073b371b490b1a5b573b173b073b371b1a5b394b173b490b073b571b371b1a55273b173a173b37140313270a387b1a5b493b573537143717031)) = box27688_9_gram41_run0 := by decide +kernel

private def box27688_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram41_run0.bind (run row27688Orientation.signs 32 0x52b6b1a5b394b273b571b173b0737532b3715371b49052b6b1a5b394b2735273b173b0737532b571b3715371b49052b6b394b273b173b0737532b571b371b49052b6b1a5b394b273b173b073b571b371b490b1a5b394b573b173))).map Grid.toRows)
private def box27688_9_gram41_run32 : Option (Grid 12) := box27688_9_gram41_run32Rows.map Grid.ofRows
private theorem box27688_9_gram41_run32_eq : (box27688_9_gram41_run0.bind (run row27688Orientation.signs 32 0x52b6b1a5b394b273b571b173b0737532b3715371b49052b6b1a5b394b2735273b173b0737532b571b3715371b49052b6b394b273b173b0737532b571b371b49052b6b1a5b394b273b173b073b571b371b490b1a5b394b573b173)) = box27688_9_gram41_run32 := by decide +kernel

private def box27688_9_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram41_run32.bind (run row27688Orientation.signs 13 0x52b6b1a5b394b273b571b173b0737532b3715371b49052b6b1a5))).map Grid.toRows)
private def box27688_9_gram41_run64 : Option (Grid 12) := box27688_9_gram41_run64Rows.map Grid.ofRows
private theorem box27688_9_gram41_run64_eq : (box27688_9_gram41_run32.bind (run row27688Orientation.signs 13 0x52b6b1a5b394b273b571b173b0737532b3715371b49052b6b1a5)) = box27688_9_gram41_run64 := by decide +kernel

private theorem box27688_9_gram41_run : box27688_9_gram40_left.bind (run row27688Orientation.signs 77 0x52b6b1a5b394b273b571b173b0737532b3715371b49052b6b1a5b394b2735273b173b0737532b571b3715371b49052b6b394b273b173b0737532b571b371b49052b6b1a5b394b273b173b073b571b371b490b1a5b394b573b173b073b490b394b073b371b490b1a5b573b173b073b371b1a5b394b173b490b073b571b371b1a55273b173a173b37140313270a387b1a5b493b573537143717031) = box27688_9_gram41_run64 :=
  run_from_eq row27688Orientation.signs 32 45 0x52b6b1a5b394b273b571b173b0737532b3715371b49052b6b1a5b394b2735273b173b0737532b571b3715371b49052b6b394b273b173b0737532b571b371b49052b6b1a5b394b273b173b073b571b371b490b1a5b394b573b173b073b490b394b073b371b490b1a5b573b173b073b371b1a5b394b173b490b073b571b371b1a55273b173a173b37140313270a387b1a5b493b573537143717031 box27688_9_gram41_run0_eq (run_from_eq row27688Orientation.signs 32 13 0x52b6b1a5b394b273b571b173b0737532b3715371b49052b6b1a5b394b2735273b173b0737532b571b3715371b49052b6b394b273b173b0737532b571b371b49052b6b1a5b394b273b173b073b571b371b490b1a5b394b573b173 box27688_9_gram41_run32_eq (box27688_9_gram41_run64_eq))

private def box27688_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram41_run64 0 0 1 7 (-74817066523812) false).map Grid.toRows)
private def box27688_9_gram41_left : Option (Grid 12) := box27688_9_gram41_leftRows.map Grid.ofRows
private theorem box27688_9_gram41_left_eq : splitChild? row27688Orientation.signs box27688_9_gram41_run64 0 0 1 7 (-74817066523812) false = box27688_9_gram41_left := by decide +kernel

private def box27688_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram41_run64 0 0 1 7 (-74817066523812) true).map Grid.toRows)
private def box27688_9_gram41_right : Option (Grid 12) := box27688_9_gram41_rightRows.map Grid.ofRows
private theorem box27688_9_gram41_right_eq : splitChild? row27688Orientation.signs box27688_9_gram41_run64 0 0 1 7 (-74817066523812) true = box27688_9_gram41_right := by decide +kernel

private def box27688_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram41_left.bind (run row27688Orientation.signs 32 0xa251a28752b6a17575a3b573b27382732173753275a1b371a371537182703270a18752b6b1a5b394b19475a3b2735273a173817380739143753275a1b571b371a371537143717031b490))).map Grid.toRows)
private def box27688_9_gram42_run0 : Option (Grid 12) := box27688_9_gram42_run0Rows.map Grid.ofRows
private theorem box27688_9_gram42_run0_eq : (box27688_9_gram41_left.bind (run row27688Orientation.signs 32 0xa251a28752b6a17575a3b573b27382732173753275a1b371a371537182703270a18752b6b1a5b394b19475a3b2735273a173817380739143753275a1b571b371a371537143717031b490)) = box27688_9_gram42_run0 := by decide +kernel

private def box27688_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram42_run0.bind (run row27688Orientation.signs 5 0xa251a28752b6a17575a3))).map Grid.toRows)
private def box27688_9_gram42_run32 : Option (Grid 12) := box27688_9_gram42_run32Rows.map Grid.ofRows
private theorem box27688_9_gram42_run32_eq : (box27688_9_gram42_run0.bind (run row27688Orientation.signs 5 0xa251a28752b6a17575a3)) = box27688_9_gram42_run32 := by decide +kernel

private theorem box27688_9_gram42_run : box27688_9_gram41_left.bind (run row27688Orientation.signs 37 0xa251a28752b6a17575a3b573b27382732173753275a1b371a371537182703270a18752b6b1a5b394b19475a3b2735273a173817380739143753275a1b571b371a371537143717031b490) = box27688_9_gram42_run32 :=
  run_from_eq row27688Orientation.signs 32 5 0xa251a28752b6a17575a3b573b27382732173753275a1b371a371537182703270a18752b6b1a5b394b19475a3b2735273a173817380739143753275a1b571b371a371537143717031b490 box27688_9_gram42_run0_eq (box27688_9_gram42_run32_eq)

def box27688_9_gram42 : Tree 12 := .close 37 0xa251a28752b6a17575a3b573b27382732173753275a1b371a371537182703270a18752b6b1a5b394b19475a3b2735273a173817380739143753275a1b571b371a371537143717031b490
private theorem box27688_9_gram42_checked : box27688_9_gram42.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box27688_9_gram42_run (by decide +kernel)

private def box27688_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram41_right.bind (run row27688Orientation.signs 10 0x52b6b573b273527375a13270a187b39443717031))).map Grid.toRows)
private def box27688_9_gram43_run0 : Option (Grid 12) := box27688_9_gram43_run0Rows.map Grid.ofRows
private theorem box27688_9_gram43_run0_eq : (box27688_9_gram41_right.bind (run row27688Orientation.signs 10 0x52b6b573b273527375a13270a187b39443717031)) = box27688_9_gram43_run0 := by decide +kernel

private theorem box27688_9_gram43_run : box27688_9_gram41_right.bind (run row27688Orientation.signs 10 0x52b6b573b273527375a13270a187b39443717031) = box27688_9_gram43_run0 :=
  box27688_9_gram43_run0_eq

def box27688_9_gram43 : Tree 12 := .close 10 0x52b6b573b273527375a13270a187b39443717031
private theorem box27688_9_gram43_checked : box27688_9_gram43.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram43_run (by decide +kernel)

def box27688_9_gram41 : Tree 12 := .split 77 0x52b6b1a5b394b273b571b173b0737532b3715371b49052b6b1a5b394b2735273b173b0737532b571b3715371b49052b6b394b273b173b0737532b571b371b49052b6b1a5b394b273b173b073b571b371b490b1a5b394b573b173b073b490b394b073b371b490b1a5b573b173b073b371b1a5b394b173b490b073b571b371b1a55273b173a173b37140313270a387b1a5b493b573537143717031 1 7 (-74817066523812) box27688_9_gram42 box27688_9_gram43
private theorem box27688_9_gram41_checked : box27688_9_gram41.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram41_run box27688_9_gram41_left_eq box27688_9_gram41_right_eq box27688_9_gram42_checked box27688_9_gram43_checked

private def box27688_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram40_right.bind (run row27688Orientation.signs 27 0x43b9b475b375b573b5627532547152b6b26575a3b573b27352735371b3a952b6b37575a3b573b2733270a940b3a9a387a08780737031))).map Grid.toRows)
private def box27688_9_gram44_run0 : Option (Grid 12) := box27688_9_gram44_run0Rows.map Grid.ofRows
private theorem box27688_9_gram44_run0_eq : (box27688_9_gram40_right.bind (run row27688Orientation.signs 27 0x43b9b475b375b573b5627532547152b6b26575a3b573b27352735371b3a952b6b37575a3b573b2733270a940b3a9a387a08780737031)) = box27688_9_gram44_run0 := by decide +kernel

private theorem box27688_9_gram44_run : box27688_9_gram40_right.bind (run row27688Orientation.signs 27 0x43b9b475b375b573b5627532547152b6b26575a3b573b27352735371b3a952b6b37575a3b573b2733270a940b3a9a387a08780737031) = box27688_9_gram44_run0 :=
  box27688_9_gram44_run0_eq

def box27688_9_gram44 : Tree 12 := .close 27 0x43b9b475b375b573b5627532547152b6b26575a3b573b27352735371b3a952b6b37575a3b573b2733270a940b3a9a387a08780737031
private theorem box27688_9_gram44_checked : box27688_9_gram44.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram44_run (by decide +kernel)

def box27688_9_gram40 : Tree 12 := .split 13 0xa940a0735371b3757581a4714031b0a7a187a087817343717031 3 7 (32894354008299) box27688_9_gram41 box27688_9_gram44
private theorem box27688_9_gram40_checked : box27688_9_gram40.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box27688_9_gram40_run box27688_9_gram40_left_eq box27688_9_gram40_right_eq box27688_9_gram41_checked box27688_9_gram44_checked

def box27688_9_gram34 : Tree 12 := .split 2 0x75a3a387 1 7 (-80539250930689) box27688_9_gram35 box27688_9_gram40
private theorem box27688_9_gram34_checked : box27688_9_gram34.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram34_run box27688_9_gram34_left_eq box27688_9_gram34_right_eq box27688_9_gram35_checked box27688_9_gram40_checked

private def box27688_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram33_right.bind (run row27688Orientation.signs 3 0xa387a0877031))).map Grid.toRows)
private def box27688_9_gram45_run0 : Option (Grid 12) := box27688_9_gram45_run0Rows.map Grid.ofRows
private theorem box27688_9_gram45_run0_eq : (box27688_9_gram33_right.bind (run row27688Orientation.signs 3 0xa387a0877031)) = box27688_9_gram45_run0 := by decide +kernel

private theorem box27688_9_gram45_run : box27688_9_gram33_right.bind (run row27688Orientation.signs 3 0xa387a0877031) = box27688_9_gram45_run0 :=
  box27688_9_gram45_run0_eq

private def box27688_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram45_run0 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27688_9_gram45_left : Option (Grid 12) := box27688_9_gram45_leftRows.map Grid.ofRows
private theorem box27688_9_gram45_left_eq : splitChild? row27688Orientation.signs box27688_9_gram45_run0 0 0 1 7 (-80539250930689) false = box27688_9_gram45_left := by decide +kernel

private def box27688_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram45_run0 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27688_9_gram45_right : Option (Grid 12) := box27688_9_gram45_rightRows.map Grid.ofRows
private theorem box27688_9_gram45_right_eq : splitChild? row27688Orientation.signs box27688_9_gram45_run0 0 0 1 7 (-80539250930689) true = box27688_9_gram45_right := by decide +kernel

private theorem box27688_9_gram46_run : box27688_9_gram45_left.bind (run row27688Orientation.signs 0 0x0) = box27688_9_gram45_left :=
  run_from_zero row27688Orientation.signs 0 box27688_9_gram45_left

private def box27688_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram45_left 0 0 3 7 (52048248301070) false).map Grid.toRows)
private def box27688_9_gram46_left : Option (Grid 12) := box27688_9_gram46_leftRows.map Grid.ofRows
private theorem box27688_9_gram46_left_eq : splitChild? row27688Orientation.signs box27688_9_gram45_left 0 0 3 7 (52048248301070) false = box27688_9_gram46_left := by decide +kernel

private def box27688_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram45_left 0 0 3 7 (52048248301070) true).map Grid.toRows)
private def box27688_9_gram46_right : Option (Grid 12) := box27688_9_gram46_rightRows.map Grid.ofRows
private theorem box27688_9_gram46_right_eq : splitChild? row27688Orientation.signs box27688_9_gram45_left 0 0 3 7 (52048248301070) true = box27688_9_gram46_right := by decide +kernel

private def box27688_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram46_left.bind (run row27688Orientation.signs 16 0x7152753252b675a3b573b2735273217353713270b3a9a387b37575a3a9737031))).map Grid.toRows)
private def box27688_9_gram47_run0 : Option (Grid 12) := box27688_9_gram47_run0Rows.map Grid.ofRows
private theorem box27688_9_gram47_run0_eq : (box27688_9_gram46_left.bind (run row27688Orientation.signs 16 0x7152753252b675a3b573b2735273217353713270b3a9a387b37575a3a9737031)) = box27688_9_gram47_run0 := by decide +kernel

private theorem box27688_9_gram47_run : box27688_9_gram46_left.bind (run row27688Orientation.signs 16 0x7152753252b675a3b573b2735273217353713270b3a9a387b37575a3a9737031) = box27688_9_gram47_run0 :=
  box27688_9_gram47_run0_eq

def box27688_9_gram47 : Tree 12 := .close 16 0x7152753252b675a3b573b2735273217353713270b3a9a387b37575a3a9737031
private theorem box27688_9_gram47_checked : box27688_9_gram47.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box27688_9_gram47_run (by decide +kernel)

private def box27688_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram46_right.bind (run row27688Orientation.signs 11 0x52b652a3b573b273a2733270b3a7a387b37575a37031))).map Grid.toRows)
private def box27688_9_gram48_run0 : Option (Grid 12) := box27688_9_gram48_run0Rows.map Grid.ofRows
private theorem box27688_9_gram48_run0_eq : (box27688_9_gram46_right.bind (run row27688Orientation.signs 11 0x52b652a3b573b273a2733270b3a7a387b37575a37031)) = box27688_9_gram48_run0 := by decide +kernel

private theorem box27688_9_gram48_run : box27688_9_gram46_right.bind (run row27688Orientation.signs 11 0x52b652a3b573b273a2733270b3a7a387b37575a37031) = box27688_9_gram48_run0 :=
  box27688_9_gram48_run0_eq

def box27688_9_gram48 : Tree 12 := .close 11 0x52b652a3b573b273a2733270b3a7a387b37575a37031
private theorem box27688_9_gram48_checked : box27688_9_gram48.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram48_run (by decide +kernel)

def box27688_9_gram46 : Tree 12 := .split 0 0x0 3 7 (52048248301070) box27688_9_gram47 box27688_9_gram48
private theorem box27688_9_gram46_checked : box27688_9_gram46.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram46_run box27688_9_gram46_left_eq box27688_9_gram46_right_eq box27688_9_gram47_checked box27688_9_gram48_checked

private def box27688_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram45_right.bind (run row27688Orientation.signs 5 0xa940a471a1878173a073))).map Grid.toRows)
private def box27688_9_gram49_run0 : Option (Grid 12) := box27688_9_gram49_run0Rows.map Grid.ofRows
private theorem box27688_9_gram49_run0_eq : (box27688_9_gram45_right.bind (run row27688Orientation.signs 5 0xa940a471a1878173a073)) = box27688_9_gram49_run0 := by decide +kernel

private theorem box27688_9_gram49_run : box27688_9_gram45_right.bind (run row27688Orientation.signs 5 0xa940a471a1878173a073) = box27688_9_gram49_run0 :=
  box27688_9_gram49_run0_eq

private def box27688_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram49_run0 0 0 3 7 (52048248301070) false).map Grid.toRows)
private def box27688_9_gram49_left : Option (Grid 12) := box27688_9_gram49_leftRows.map Grid.ofRows
private theorem box27688_9_gram49_left_eq : splitChild? row27688Orientation.signs box27688_9_gram49_run0 0 0 3 7 (52048248301070) false = box27688_9_gram49_left := by decide +kernel

private def box27688_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram49_run0 0 0 3 7 (52048248301070) true).map Grid.toRows)
private def box27688_9_gram49_right : Option (Grid 12) := box27688_9_gram49_rightRows.map Grid.ofRows
private theorem box27688_9_gram49_right_eq : splitChild? row27688Orientation.signs box27688_9_gram49_run0 0 0 3 7 (52048248301070) true = box27688_9_gram49_right := by decide +kernel

private def box27688_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram49_left.bind (run row27688Orientation.signs 11 0x52b6b573b273527353713270b3a9a387b37575a37031))).map Grid.toRows)
private def box27688_9_gram50_run0 : Option (Grid 12) := box27688_9_gram50_run0Rows.map Grid.ofRows
private theorem box27688_9_gram50_run0_eq : (box27688_9_gram49_left.bind (run row27688Orientation.signs 11 0x52b6b573b273527353713270b3a9a387b37575a37031)) = box27688_9_gram50_run0 := by decide +kernel

private theorem box27688_9_gram50_run : box27688_9_gram49_left.bind (run row27688Orientation.signs 11 0x52b6b573b273527353713270b3a9a387b37575a37031) = box27688_9_gram50_run0 :=
  box27688_9_gram50_run0_eq

def box27688_9_gram50 : Tree 12 := .close 11 0x52b6b573b273527353713270b3a9a387b37575a37031
private theorem box27688_9_gram50_checked : box27688_9_gram50.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box27688_9_gram50_run (by decide +kernel)

private def box27688_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram49_right.bind (run row27688Orientation.signs 9 0x52b6b573b27352733270b3a7a38775a37031))).map Grid.toRows)
private def box27688_9_gram51_run0 : Option (Grid 12) := box27688_9_gram51_run0Rows.map Grid.ofRows
private theorem box27688_9_gram51_run0_eq : (box27688_9_gram49_right.bind (run row27688Orientation.signs 9 0x52b6b573b27352733270b3a7a38775a37031)) = box27688_9_gram51_run0 := by decide +kernel

private theorem box27688_9_gram51_run : box27688_9_gram49_right.bind (run row27688Orientation.signs 9 0x52b6b573b27352733270b3a7a38775a37031) = box27688_9_gram51_run0 :=
  box27688_9_gram51_run0_eq

def box27688_9_gram51 : Tree 12 := .close 9 0x52b6b573b27352733270b3a7a38775a37031
private theorem box27688_9_gram51_checked : box27688_9_gram51.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram51_run (by decide +kernel)

def box27688_9_gram49 : Tree 12 := .split 5 0xa940a471a1878173a073 3 7 (52048248301070) box27688_9_gram50 box27688_9_gram51
private theorem box27688_9_gram49_checked : box27688_9_gram49.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box27688_9_gram49_run box27688_9_gram49_left_eq box27688_9_gram49_right_eq box27688_9_gram50_checked box27688_9_gram51_checked

def box27688_9_gram45 : Tree 12 := .split 3 0xa387a0877031 1 7 (-80539250930689) box27688_9_gram46 box27688_9_gram49
private theorem box27688_9_gram45_checked : box27688_9_gram45.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram33_right = true :=
  Tree.checkToFrom_split_eq box27688_9_gram45_run box27688_9_gram45_left_eq box27688_9_gram45_right_eq box27688_9_gram46_checked box27688_9_gram49_checked

def box27688_9_gram33 : Tree 12 := .split 1 0x7541 3 7 (42471301154685) box27688_9_gram34 box27688_9_gram45
private theorem box27688_9_gram33_checked : box27688_9_gram33.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box27688_9_gram33_run box27688_9_gram33_left_eq box27688_9_gram33_right_eq box27688_9_gram34_checked box27688_9_gram45_checked

def box27688_9_gram19 : Tree 12 := .split 0 0x0 1 7 (-91983619744444) box27688_9_gram20 box27688_9_gram33
private theorem box27688_9_gram19_checked : box27688_9_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram19_run box27688_9_gram19_left_eq box27688_9_gram19_right_eq box27688_9_gram20_checked box27688_9_gram33_checked

private def box27688_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram18_right.bind (run row27688Orientation.signs 32 0x7532325032b752b6b265b7a3b5a375a3b27352733270b3a7a38752b6b3a5738575a37083b5738573805370315031b3a7a38753877385758385735387738575a38051a387508480737031))).map Grid.toRows)
private def box27688_9_gram52_run0 : Option (Grid 12) := box27688_9_gram52_run0Rows.map Grid.ofRows
private theorem box27688_9_gram52_run0_eq : (box27688_9_gram18_right.bind (run row27688Orientation.signs 32 0x7532325032b752b6b265b7a3b5a375a3b27352733270b3a7a38752b6b3a5738575a37083b5738573805370315031b3a7a38753877385758385735387738575a38051a387508480737031)) = box27688_9_gram52_run0 := by decide +kernel

private def box27688_9_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram52_run0.bind (run row27688Orientation.signs 5 0x7532325032b752b6b265))).map Grid.toRows)
private def box27688_9_gram52_run32 : Option (Grid 12) := box27688_9_gram52_run32Rows.map Grid.ofRows
private theorem box27688_9_gram52_run32_eq : (box27688_9_gram52_run0.bind (run row27688Orientation.signs 5 0x7532325032b752b6b265)) = box27688_9_gram52_run32 := by decide +kernel

private theorem box27688_9_gram52_run : box27688_9_gram18_right.bind (run row27688Orientation.signs 37 0x7532325032b752b6b265b7a3b5a375a3b27352733270b3a7a38752b6b3a5738575a37083b5738573805370315031b3a7a38753877385758385735387738575a38051a387508480737031) = box27688_9_gram52_run32 :=
  run_from_eq row27688Orientation.signs 32 5 0x7532325032b752b6b265b7a3b5a375a3b27352733270b3a7a38752b6b3a5738575a37083b5738573805370315031b3a7a38753877385758385735387738575a38051a387508480737031 box27688_9_gram52_run0_eq (box27688_9_gram52_run32_eq)

def box27688_9_gram52 : Tree 12 := .close 37 0x7532325032b752b6b265b7a3b5a375a3b27352733270b3a7a38752b6b3a5738575a37083b5738573805370315031b3a7a38753877385758385735387738575a38051a387508480737031
private theorem box27688_9_gram52_checked : box27688_9_gram52.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram52_run (by decide +kernel)

def box27688_9_gram18 : Tree 12 := .split 0 0x0 3 7 (61625195447456) box27688_9_gram19 box27688_9_gram52
private theorem box27688_9_gram18_checked : box27688_9_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram18_run box27688_9_gram18_left_eq box27688_9_gram18_right_eq box27688_9_gram19_checked box27688_9_gram52_checked

private def box27688_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram17_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_9_gram53_run0 : Option (Grid 12) := box27688_9_gram53_run0Rows.map Grid.ofRows
private theorem box27688_9_gram53_run0_eq : (box27688_9_gram17_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_9_gram53_run0 := by decide +kernel

private theorem box27688_9_gram53_run : box27688_9_gram17_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_9_gram53_run0 :=
  box27688_9_gram53_run0_eq

private def box27688_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram53_run0 0 0 3 7 (61115391886036) false).map Grid.toRows)
private def box27688_9_gram53_left : Option (Grid 12) := box27688_9_gram53_leftRows.map Grid.ofRows
private theorem box27688_9_gram53_left_eq : splitChild? row27688Orientation.signs box27688_9_gram53_run0 0 0 3 7 (61115391886036) false = box27688_9_gram53_left := by decide +kernel

private def box27688_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram53_run0 0 0 3 7 (61115391886036) true).map Grid.toRows)
private def box27688_9_gram53_right : Option (Grid 12) := box27688_9_gram53_rightRows.map Grid.ofRows
private theorem box27688_9_gram53_right_eq : splitChild? row27688Orientation.signs box27688_9_gram53_run0 0 0 3 7 (61115391886036) true = box27688_9_gram53_right := by decide +kernel

private def box27688_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram53_left.bind (run row27688Orientation.signs 5 0x32702130703232707031))).map Grid.toRows)
private def box27688_9_gram54_run0 : Option (Grid 12) := box27688_9_gram54_run0Rows.map Grid.ofRows
private theorem box27688_9_gram54_run0_eq : (box27688_9_gram53_left.bind (run row27688Orientation.signs 5 0x32702130703232707031)) = box27688_9_gram54_run0 := by decide +kernel

private theorem box27688_9_gram54_run : box27688_9_gram53_left.bind (run row27688Orientation.signs 5 0x32702130703232707031) = box27688_9_gram54_run0 :=
  box27688_9_gram54_run0_eq

private def box27688_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram54_run0 0 0 1 7 (-46206144489424) false).map Grid.toRows)
private def box27688_9_gram54_left : Option (Grid 12) := box27688_9_gram54_leftRows.map Grid.ofRows
private theorem box27688_9_gram54_left_eq : splitChild? row27688Orientation.signs box27688_9_gram54_run0 0 0 1 7 (-46206144489424) false = box27688_9_gram54_left := by decide +kernel

private def box27688_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram54_run0 0 0 1 7 (-46206144489424) true).map Grid.toRows)
private def box27688_9_gram54_right : Option (Grid 12) := box27688_9_gram54_rightRows.map Grid.ofRows
private theorem box27688_9_gram54_right_eq : splitChild? row27688Orientation.signs box27688_9_gram54_run0 0 0 1 7 (-46206144489424) true = box27688_9_gram54_right := by decide +kernel

private def box27688_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram54_left.bind (run row27688Orientation.signs 1 0xa187))).map Grid.toRows)
private def box27688_9_gram55_run0 : Option (Grid 12) := box27688_9_gram55_run0Rows.map Grid.ofRows
private theorem box27688_9_gram55_run0_eq : (box27688_9_gram54_left.bind (run row27688Orientation.signs 1 0xa187)) = box27688_9_gram55_run0 := by decide +kernel

private theorem box27688_9_gram55_run : box27688_9_gram54_left.bind (run row27688Orientation.signs 1 0xa187) = box27688_9_gram55_run0 :=
  box27688_9_gram55_run0_eq

private def box27688_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram55_run0 0 0 3 7 (42216399373975) false).map Grid.toRows)
private def box27688_9_gram55_left : Option (Grid 12) := box27688_9_gram55_leftRows.map Grid.ofRows
private theorem box27688_9_gram55_left_eq : splitChild? row27688Orientation.signs box27688_9_gram55_run0 0 0 3 7 (42216399373975) false = box27688_9_gram55_left := by decide +kernel

private def box27688_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram55_run0 0 0 3 7 (42216399373975) true).map Grid.toRows)
private def box27688_9_gram55_right : Option (Grid 12) := box27688_9_gram55_rightRows.map Grid.ofRows
private theorem box27688_9_gram55_right_eq : splitChild? row27688Orientation.signs box27688_9_gram55_run0 0 0 3 7 (42216399373975) true = box27688_9_gram55_right := by decide +kernel

private def box27688_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram55_left.bind (run row27688Orientation.signs 18 0x21732130321021303210217332102130b3754375217375813270b0a7a087817380737031))).map Grid.toRows)
private def box27688_9_gram56_run0 : Option (Grid 12) := box27688_9_gram56_run0Rows.map Grid.ofRows
private theorem box27688_9_gram56_run0_eq : (box27688_9_gram55_left.bind (run row27688Orientation.signs 18 0x21732130321021303210217332102130b3754375217375813270b0a7a087817380737031)) = box27688_9_gram56_run0 := by decide +kernel

private theorem box27688_9_gram56_run : box27688_9_gram55_left.bind (run row27688Orientation.signs 18 0x21732130321021303210217332102130b3754375217375813270b0a7a087817380737031) = box27688_9_gram56_run0 :=
  box27688_9_gram56_run0_eq

private def box27688_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram56_run0 0 0 1 7 (-57650513303179) false).map Grid.toRows)
private def box27688_9_gram56_left : Option (Grid 12) := box27688_9_gram56_leftRows.map Grid.ofRows
private theorem box27688_9_gram56_left_eq : splitChild? row27688Orientation.signs box27688_9_gram56_run0 0 0 1 7 (-57650513303179) false = box27688_9_gram56_left := by decide +kernel

private def box27688_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram56_run0 0 0 1 7 (-57650513303179) true).map Grid.toRows)
private def box27688_9_gram56_right : Option (Grid 12) := box27688_9_gram56_rightRows.map Grid.ofRows
private theorem box27688_9_gram56_right_eq : splitChild? row27688Orientation.signs box27688_9_gram56_run0 0 0 1 7 (-57650513303179) true = box27688_9_gram56_right := by decide +kernel

private def box27688_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram56_left.bind (run row27688Orientation.signs 10 0xa940b175b571a4714031b1a7a187b17353714371))).map Grid.toRows)
private def box27688_9_gram57_run0 : Option (Grid 12) := box27688_9_gram57_run0Rows.map Grid.ofRows
private theorem box27688_9_gram57_run0_eq : (box27688_9_gram56_left.bind (run row27688Orientation.signs 10 0xa940b175b571a4714031b1a7a187b17353714371)) = box27688_9_gram57_run0 := by decide +kernel

private theorem box27688_9_gram57_run : box27688_9_gram56_left.bind (run row27688Orientation.signs 10 0xa940b175b571a4714031b1a7a187b17353714371) = box27688_9_gram57_run0 :=
  box27688_9_gram57_run0_eq

private def box27688_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram57_run0 0 0 3 7 (32766903117944) false).map Grid.toRows)
private def box27688_9_gram57_left : Option (Grid 12) := box27688_9_gram57_leftRows.map Grid.ofRows
private theorem box27688_9_gram57_left_eq : splitChild? row27688Orientation.signs box27688_9_gram57_run0 0 0 3 7 (32766903117944) false = box27688_9_gram57_left := by decide +kernel

private def box27688_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram57_run0 0 0 3 7 (32766903117944) true).map Grid.toRows)
private def box27688_9_gram57_right : Option (Grid 12) := box27688_9_gram57_rightRows.map Grid.ofRows
private theorem box27688_9_gram57_right_eq : splitChild? row27688Orientation.signs box27688_9_gram57_run0 0 0 3 7 (32766903117944) true = box27688_9_gram57_right := by decide +kernel

private def box27688_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram57_left.bind (run row27688Orientation.signs 23 0xa152a28752b6b573b27382735273b37153713210b1a5b394a1732173b49082703270a387b0738073b37143717031))).map Grid.toRows)
private def box27688_9_gram58_run0 : Option (Grid 12) := box27688_9_gram58_run0Rows.map Grid.ofRows
private theorem box27688_9_gram58_run0_eq : (box27688_9_gram57_left.bind (run row27688Orientation.signs 23 0xa152a28752b6b573b27382735273b37153713210b1a5b394a1732173b49082703270a387b0738073b37143717031)) = box27688_9_gram58_run0 := by decide +kernel

private theorem box27688_9_gram58_run : box27688_9_gram57_left.bind (run row27688Orientation.signs 23 0xa152a28752b6b573b27382735273b37153713210b1a5b394a1732173b49082703270a387b0738073b37143717031) = box27688_9_gram58_run0 :=
  box27688_9_gram58_run0_eq

def box27688_9_gram58 : Tree 12 := .close 23 0xa152a28752b6b573b27382735273b37153713210b1a5b394a1732173b49082703270a387b0738073b37143717031
private theorem box27688_9_gram58_checked : box27688_9_gram58.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box27688_9_gram58_run (by decide +kernel)

private def box27688_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram57_right.bind (run row27688Orientation.signs 9 0x753252b675a3b573b2733270b3a9a3877031))).map Grid.toRows)
private def box27688_9_gram59_run0 : Option (Grid 12) := box27688_9_gram59_run0Rows.map Grid.ofRows
private theorem box27688_9_gram59_run0_eq : (box27688_9_gram57_right.bind (run row27688Orientation.signs 9 0x753252b675a3b573b2733270b3a9a3877031)) = box27688_9_gram59_run0 := by decide +kernel

private theorem box27688_9_gram59_run : box27688_9_gram57_right.bind (run row27688Orientation.signs 9 0x753252b675a3b573b2733270b3a9a3877031) = box27688_9_gram59_run0 :=
  box27688_9_gram59_run0_eq

def box27688_9_gram59 : Tree 12 := .close 9 0x753252b675a3b573b2733270b3a9a3877031
private theorem box27688_9_gram59_checked : box27688_9_gram59.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram59_run (by decide +kernel)

def box27688_9_gram57 : Tree 12 := .split 10 0xa940b175b571a4714031b1a7a187b17353714371 3 7 (32766903117944) box27688_9_gram58 box27688_9_gram59
private theorem box27688_9_gram57_checked : box27688_9_gram57.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram57_run box27688_9_gram57_left_eq box27688_9_gram57_right_eq box27688_9_gram58_checked box27688_9_gram59_checked

private def box27688_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram56_right.bind (run row27688Orientation.signs 28 0x753275a152b6a175b2737532b371321052b6b175b27352732173b571b371537121303210b1a7a187b175b573b17321737581537121303210))).map Grid.toRows)
private def box27688_9_gram60_run0 : Option (Grid 12) := box27688_9_gram60_run0Rows.map Grid.ofRows
private theorem box27688_9_gram60_run0_eq : (box27688_9_gram56_right.bind (run row27688Orientation.signs 28 0x753275a152b6a175b2737532b371321052b6b175b27352732173b571b371537121303210b1a7a187b175b573b17321737581537121303210)) = box27688_9_gram60_run0 := by decide +kernel

private theorem box27688_9_gram60_run : box27688_9_gram56_right.bind (run row27688Orientation.signs 28 0x753275a152b6a175b2737532b371321052b6b175b27352732173b571b371537121303210b1a7a187b175b573b17321737581537121303210) = box27688_9_gram60_run0 :=
  box27688_9_gram60_run0_eq

def box27688_9_gram60 : Tree 12 := .close 28 0x753275a152b6a175b2737532b371321052b6b175b27352732173b571b371537121303210b1a7a187b175b573b17321737581537121303210
private theorem box27688_9_gram60_checked : box27688_9_gram60.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram60_run (by decide +kernel)

def box27688_9_gram56 : Tree 12 := .split 18 0x21732130321021303210217332102130b3754375217375813270b0a7a087817380737031 1 7 (-57650513303179) box27688_9_gram57 box27688_9_gram60
private theorem box27688_9_gram56_checked : box27688_9_gram56.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram56_run box27688_9_gram56_left_eq box27688_9_gram56_right_eq box27688_9_gram57_checked box27688_9_gram60_checked

private def box27688_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram55_right.bind (run row27688Orientation.signs 18 0xb173403143a7b375b175a17575a35083b573a4715371b3a975a3a973b173a387a0878073))).map Grid.toRows)
private def box27688_9_gram61_run0 : Option (Grid 12) := box27688_9_gram61_run0Rows.map Grid.ofRows
private theorem box27688_9_gram61_run0_eq : (box27688_9_gram55_right.bind (run row27688Orientation.signs 18 0xb173403143a7b375b175a17575a35083b573a4715371b3a975a3a973b173a387a0878073)) = box27688_9_gram61_run0 := by decide +kernel

private theorem box27688_9_gram61_run : box27688_9_gram55_right.bind (run row27688Orientation.signs 18 0xb173403143a7b375b175a17575a35083b573a4715371b3a975a3a973b173a387a0878073) = box27688_9_gram61_run0 :=
  box27688_9_gram61_run0_eq

private def box27688_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram61_run0 0 0 1 7 (-57650513303179) false).map Grid.toRows)
private def box27688_9_gram61_left : Option (Grid 12) := box27688_9_gram61_leftRows.map Grid.ofRows
private theorem box27688_9_gram61_left_eq : splitChild? row27688Orientation.signs box27688_9_gram61_run0 0 0 1 7 (-57650513303179) false = box27688_9_gram61_left := by decide +kernel

private def box27688_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_9_gram61_run0 0 0 1 7 (-57650513303179) true).map Grid.toRows)
private def box27688_9_gram61_right : Option (Grid 12) := box27688_9_gram61_rightRows.map Grid.ofRows
private theorem box27688_9_gram61_right_eq : splitChild? row27688Orientation.signs box27688_9_gram61_run0 0 0 1 7 (-57650513303179) true = box27688_9_gram61_right := by decide +kernel

private def box27688_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram61_left.bind (run row27688Orientation.signs 32 0x32a7a375327575a3a25353a2a3527532537152b6b573b273a27375323270b3a952b6b2735273705150313270a940b37575a3a0735073b571a471537170517031))).map Grid.toRows)
private def box27688_9_gram62_run0 : Option (Grid 12) := box27688_9_gram62_run0Rows.map Grid.ofRows
private theorem box27688_9_gram62_run0_eq : (box27688_9_gram61_left.bind (run row27688Orientation.signs 32 0x32a7a375327575a3a25353a2a3527532537152b6b573b273a27375323270b3a952b6b2735273705150313270a940b37575a3a0735073b571a471537170517031)) = box27688_9_gram62_run0 := by decide +kernel

private theorem box27688_9_gram62_run : box27688_9_gram61_left.bind (run row27688Orientation.signs 32 0x32a7a375327575a3a25353a2a3527532537152b6b573b273a27375323270b3a952b6b2735273705150313270a940b37575a3a0735073b571a471537170517031) = box27688_9_gram62_run0 :=
  box27688_9_gram62_run0_eq

def box27688_9_gram62 : Tree 12 := .close 32 0x32a7a375327575a3a25353a2a3527532537152b6b573b273a27375323270b3a952b6b2735273705150313270a940b37575a3a0735073b571a471537170517031
private theorem box27688_9_gram62_checked : box27688_9_gram62.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram61_left = true :=
  Tree.checkToFrom_close_eq box27688_9_gram62_run (by decide +kernel)

private def box27688_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram61_right.bind (run row27688Orientation.signs 13 0x52b6b2735273b57153713270b1a7a187b37575a3b57353717031))).map Grid.toRows)
private def box27688_9_gram63_run0 : Option (Grid 12) := box27688_9_gram63_run0Rows.map Grid.ofRows
private theorem box27688_9_gram63_run0_eq : (box27688_9_gram61_right.bind (run row27688Orientation.signs 13 0x52b6b2735273b57153713270b1a7a187b37575a3b57353717031)) = box27688_9_gram63_run0 := by decide +kernel

private theorem box27688_9_gram63_run : box27688_9_gram61_right.bind (run row27688Orientation.signs 13 0x52b6b2735273b57153713270b1a7a187b37575a3b57353717031) = box27688_9_gram63_run0 :=
  box27688_9_gram63_run0_eq

def box27688_9_gram63 : Tree 12 := .close 13 0x52b6b2735273b57153713270b1a7a187b37575a3b57353717031
private theorem box27688_9_gram63_checked : box27688_9_gram63.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram61_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram63_run (by decide +kernel)

def box27688_9_gram61 : Tree 12 := .split 18 0xb173403143a7b375b175a17575a35083b573a4715371b3a975a3a973b173a387a0878073 1 7 (-57650513303179) box27688_9_gram62 box27688_9_gram63
private theorem box27688_9_gram61_checked : box27688_9_gram61.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box27688_9_gram61_run box27688_9_gram61_left_eq box27688_9_gram61_right_eq box27688_9_gram62_checked box27688_9_gram63_checked

def box27688_9_gram55 : Tree 12 := .split 1 0xa187 3 7 (42216399373975) box27688_9_gram56 box27688_9_gram61
private theorem box27688_9_gram55_checked : box27688_9_gram55.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram55_run box27688_9_gram55_left_eq box27688_9_gram55_right_eq box27688_9_gram56_checked box27688_9_gram61_checked

private def box27688_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram54_right.bind (run row27688Orientation.signs 32 0x827182512130321085ba21b752b6b2655273b562b27121303210b175b265527321732130321052b673852173537121303210b5a8b8a573852173b871b57185715371327021303210b1a7a1878175b1742173758175417031))).map Grid.toRows)
private def box27688_9_gram64_run0 : Option (Grid 12) := box27688_9_gram64_run0Rows.map Grid.ofRows
private theorem box27688_9_gram64_run0_eq : (box27688_9_gram54_right.bind (run row27688Orientation.signs 32 0x827182512130321085ba21b752b6b2655273b562b27121303210b175b265527321732130321052b673852173537121303210b5a8b8a573852173b871b57185715371327021303210b1a7a1878175b1742173758175417031)) = box27688_9_gram64_run0 := by decide +kernel

private def box27688_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram64_run0.bind (run row27688Orientation.signs 12 0x827182512130321085ba21b752b6b2655273b562b2712130))).map Grid.toRows)
private def box27688_9_gram64_run32 : Option (Grid 12) := box27688_9_gram64_run32Rows.map Grid.ofRows
private theorem box27688_9_gram64_run32_eq : (box27688_9_gram64_run0.bind (run row27688Orientation.signs 12 0x827182512130321085ba21b752b6b2655273b562b2712130)) = box27688_9_gram64_run32 := by decide +kernel

private theorem box27688_9_gram64_run : box27688_9_gram54_right.bind (run row27688Orientation.signs 44 0x827182512130321085ba21b752b6b2655273b562b27121303210b175b265527321732130321052b673852173537121303210b5a8b8a573852173b871b57185715371327021303210b1a7a1878175b1742173758175417031) = box27688_9_gram64_run32 :=
  run_from_eq row27688Orientation.signs 32 12 0x827182512130321085ba21b752b6b2655273b562b27121303210b175b265527321732130321052b673852173537121303210b5a8b8a573852173b871b57185715371327021303210b1a7a1878175b1742173758175417031 box27688_9_gram64_run0_eq (box27688_9_gram64_run32_eq)

def box27688_9_gram64 : Tree 12 := .close 44 0x827182512130321085ba21b752b6b2655273b562b27121303210b175b265527321732130321052b673852173537121303210b5a8b8a573852173b871b57185715371327021303210b1a7a1878175b1742173758175417031
private theorem box27688_9_gram64_checked : box27688_9_gram64.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram64_run (by decide +kernel)

def box27688_9_gram54 : Tree 12 := .split 5 0x32702130703232707031 1 7 (-46206144489424) box27688_9_gram55 box27688_9_gram64
private theorem box27688_9_gram54_checked : box27688_9_gram54.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram54_run box27688_9_gram54_left_eq box27688_9_gram54_right_eq box27688_9_gram55_checked box27688_9_gram64_checked

private def box27688_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram53_right.bind (run row27688Orientation.signs 31 0x52b6b265b5a35273b2713270215075a35273b173705170315031b3a7a387538752b6b3a57385b175b5a37583b57385735041b3a7a3875387738575a3a387))).map Grid.toRows)
private def box27688_9_gram65_run0 : Option (Grid 12) := box27688_9_gram65_run0Rows.map Grid.ofRows
private theorem box27688_9_gram65_run0_eq : (box27688_9_gram53_right.bind (run row27688Orientation.signs 31 0x52b6b265b5a35273b2713270215075a35273b173705170315031b3a7a387538752b6b3a57385b175b5a37583b57385735041b3a7a3875387738575a3a387)) = box27688_9_gram65_run0 := by decide +kernel

private theorem box27688_9_gram65_run : box27688_9_gram53_right.bind (run row27688Orientation.signs 31 0x52b6b265b5a35273b2713270215075a35273b173705170315031b3a7a387538752b6b3a57385b175b5a37583b57385735041b3a7a3875387738575a3a387) = box27688_9_gram65_run0 :=
  box27688_9_gram65_run0_eq

def box27688_9_gram65 : Tree 12 := .close 31 0x52b6b265b5a35273b2713270215075a35273b173705170315031b3a7a387538752b6b3a57385b175b5a37583b57385735041b3a7a3875387738575a3a387
private theorem box27688_9_gram65_checked : box27688_9_gram65.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram65_run (by decide +kernel)

def box27688_9_gram53 : Tree 12 := .split 1 0x7541 3 7 (61115391886036) box27688_9_gram54 box27688_9_gram65
private theorem box27688_9_gram53_checked : box27688_9_gram53.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box27688_9_gram53_run box27688_9_gram53_left_eq box27688_9_gram53_right_eq box27688_9_gram54_checked box27688_9_gram65_checked

def box27688_9_gram17 : Tree 12 := .split 0 0x0 1 7 (-69094882116934) box27688_9_gram18 box27688_9_gram53
private theorem box27688_9_gram17_checked : box27688_9_gram17.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box27688_9_gram17_run box27688_9_gram17_left_eq box27688_9_gram17_right_eq box27688_9_gram18_checked box27688_9_gram53_checked

private def box27688_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_9_gram16_right.bind (run row27688Orientation.signs 6 0x207575a352a3758373a8a387))).map Grid.toRows)
private def box27688_9_gram66_run0 : Option (Grid 12) := box27688_9_gram66_run0Rows.map Grid.ofRows
private theorem box27688_9_gram66_run0_eq : (box27688_9_gram16_right.bind (run row27688Orientation.signs 6 0x207575a352a3758373a8a387)) = box27688_9_gram66_run0 := by decide +kernel

private theorem box27688_9_gram66_run : box27688_9_gram16_right.bind (run row27688Orientation.signs 6 0x207575a352a3758373a8a387) = box27688_9_gram66_run0 :=
  box27688_9_gram66_run0_eq

def box27688_9_gram66 : Tree 12 := .close 6 0x207575a352a3758373a8a387
private theorem box27688_9_gram66_checked : box27688_9_gram66.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27688_9_gram66_run (by decide +kernel)

def box27688_9_gram16 : Tree 12 := .split 1 0x7541 3 7 (99932984032999) box27688_9_gram17 box27688_9_gram66
theorem box27688_9_gram16_checked : box27688_9_gram16.checkToFrom row27688Orientation.signs (fun _ => false) box27688_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27688_9_gram16_run box27688_9_gram16_left_eq box27688_9_gram16_right_eq box27688_9_gram17_checked box27688_9_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
