module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box10.Bounds

/-! # Gram checks for row 27688 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27688_10_gram18_run : box27688_10_gram17_left.bind (run row27688Orientation.signs 0 0x0) = box27688_10_gram17_left :=
  run_from_zero row27688Orientation.signs 0 box27688_10_gram17_left

private def box27688_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram17_left 0 0 3 7 (62565308884137) false).map Grid.toRows)
private def box27688_10_gram18_left : Option (Grid 12) := box27688_10_gram18_leftRows.map Grid.ofRows
private theorem box27688_10_gram18_left_eq : splitChild? row27688Orientation.signs box27688_10_gram17_left 0 0 3 7 (62565308884137) false = box27688_10_gram18_left := by decide +kernel

private def box27688_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram17_left 0 0 3 7 (62565308884137) true).map Grid.toRows)
private def box27688_10_gram18_right : Option (Grid 12) := box27688_10_gram18_rightRows.map Grid.ofRows
private theorem box27688_10_gram18_right_eq : splitChild? row27688Orientation.signs box27688_10_gram17_left 0 0 3 7 (62565308884137) true = box27688_10_gram18_right := by decide +kernel

private theorem box27688_10_gram19_run : box27688_10_gram18_left.bind (run row27688Orientation.signs 0 0x0) = box27688_10_gram18_left :=
  run_from_zero row27688Orientation.signs 0 box27688_10_gram18_left

private def box27688_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram18_left 0 0 1 7 (-92325316922573) false).map Grid.toRows)
private def box27688_10_gram19_left : Option (Grid 12) := box27688_10_gram19_leftRows.map Grid.ofRows
private theorem box27688_10_gram19_left_eq : splitChild? row27688Orientation.signs box27688_10_gram18_left 0 0 1 7 (-92325316922573) false = box27688_10_gram19_left := by decide +kernel

private def box27688_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram18_left 0 0 1 7 (-92325316922573) true).map Grid.toRows)
private def box27688_10_gram19_right : Option (Grid 12) := box27688_10_gram19_rightRows.map Grid.ofRows
private theorem box27688_10_gram19_right_eq : splitChild? row27688Orientation.signs box27688_10_gram18_left 0 0 1 7 (-92325316922573) true = box27688_10_gram19_right := by decide +kernel

private theorem box27688_10_gram20_run : box27688_10_gram19_left.bind (run row27688Orientation.signs 0 0x0) = box27688_10_gram19_left :=
  run_from_zero row27688Orientation.signs 0 box27688_10_gram19_left

private def box27688_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram19_left 0 0 3 7 (43485513874193) false).map Grid.toRows)
private def box27688_10_gram20_left : Option (Grid 12) := box27688_10_gram20_leftRows.map Grid.ofRows
private theorem box27688_10_gram20_left_eq : splitChild? row27688Orientation.signs box27688_10_gram19_left 0 0 3 7 (43485513874193) false = box27688_10_gram20_left := by decide +kernel

private def box27688_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram19_left 0 0 3 7 (43485513874193) true).map Grid.toRows)
private def box27688_10_gram20_right : Option (Grid 12) := box27688_10_gram20_rightRows.map Grid.ofRows
private theorem box27688_10_gram20_right_eq : splitChild? row27688Orientation.signs box27688_10_gram19_left 0 0 3 7 (43485513874193) true = box27688_10_gram20_right := by decide +kernel

private theorem box27688_10_gram21_run : box27688_10_gram20_left.bind (run row27688Orientation.signs 0 0x0) = box27688_10_gram20_left :=
  run_from_zero row27688Orientation.signs 0 box27688_10_gram20_left

private def box27688_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram20_left 0 0 1 7 (-103645249932293) false).map Grid.toRows)
private def box27688_10_gram21_left : Option (Grid 12) := box27688_10_gram21_leftRows.map Grid.ofRows
private theorem box27688_10_gram21_left_eq : splitChild? row27688Orientation.signs box27688_10_gram20_left 0 0 1 7 (-103645249932293) false = box27688_10_gram21_left := by decide +kernel

private def box27688_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram20_left 0 0 1 7 (-103645249932293) true).map Grid.toRows)
private def box27688_10_gram21_right : Option (Grid 12) := box27688_10_gram21_rightRows.map Grid.ofRows
private theorem box27688_10_gram21_right_eq : splitChild? row27688Orientation.signs box27688_10_gram20_left 0 0 1 7 (-103645249932293) true = box27688_10_gram21_right := by decide +kernel

private def box27688_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram21_left.bind (run row27688Orientation.signs 7 0xb193b39797404031914343717031))).map Grid.toRows)
private def box27688_10_gram22_run0 : Option (Grid 12) := box27688_10_gram22_run0Rows.map Grid.ofRows
private theorem box27688_10_gram22_run0_eq : (box27688_10_gram21_left.bind (run row27688Orientation.signs 7 0xb193b39797404031914343717031)) = box27688_10_gram22_run0 := by decide +kernel

private theorem box27688_10_gram22_run : box27688_10_gram21_left.bind (run row27688Orientation.signs 7 0xb193b39797404031914343717031) = box27688_10_gram22_run0 :=
  box27688_10_gram22_run0_eq

private def box27688_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram22_run0 0 0 3 7 (33945616369221) false).map Grid.toRows)
private def box27688_10_gram22_left : Option (Grid 12) := box27688_10_gram22_leftRows.map Grid.ofRows
private theorem box27688_10_gram22_left_eq : splitChild? row27688Orientation.signs box27688_10_gram22_run0 0 0 3 7 (33945616369221) false = box27688_10_gram22_left := by decide +kernel

private def box27688_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram22_run0 0 0 3 7 (33945616369221) true).map Grid.toRows)
private def box27688_10_gram22_right : Option (Grid 12) := box27688_10_gram22_rightRows.map Grid.ofRows
private theorem box27688_10_gram22_right_eq : splitChild? row27688Orientation.signs box27688_10_gram22_run0 0 0 3 7 (33945616369221) true = box27688_10_gram22_right := by decide +kernel

private def box27688_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram22_left.bind (run row27688Orientation.signs 32 0x7321321071b991b732a5b1a521a5a152532152b6b276b573b2735273b173917376b27532b3719740b39752b6b1a575a3b573b273b173907375a19740b397a17321739073403132709740a38743717031))).map Grid.toRows)
private def box27688_10_gram23_run0 : Option (Grid 12) := box27688_10_gram23_run0Rows.map Grid.ofRows
private theorem box27688_10_gram23_run0_eq : (box27688_10_gram22_left.bind (run row27688Orientation.signs 32 0x7321321071b991b732a5b1a521a5a152532152b6b276b573b2735273b173917376b27532b3719740b39752b6b1a575a3b573b273b173907375a19740b397a17321739073403132709740a38743717031)) = box27688_10_gram23_run0 := by decide +kernel

private def box27688_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram23_run0.bind (run row27688Orientation.signs 8 0x7321321071b991b732a5b1a521a5a152))).map Grid.toRows)
private def box27688_10_gram23_run32 : Option (Grid 12) := box27688_10_gram23_run32Rows.map Grid.ofRows
private theorem box27688_10_gram23_run32_eq : (box27688_10_gram23_run0.bind (run row27688Orientation.signs 8 0x7321321071b991b732a5b1a521a5a152)) = box27688_10_gram23_run32 := by decide +kernel

private theorem box27688_10_gram23_run : box27688_10_gram22_left.bind (run row27688Orientation.signs 40 0x7321321071b991b732a5b1a521a5a152532152b6b276b573b2735273b173917376b27532b3719740b39752b6b1a575a3b573b273b173907375a19740b397a17321739073403132709740a38743717031) = box27688_10_gram23_run32 :=
  run_from_eq row27688Orientation.signs 32 8 0x7321321071b991b732a5b1a521a5a152532152b6b276b573b2735273b173917376b27532b3719740b39752b6b1a575a3b573b273b173907375a19740b397a17321739073403132709740a38743717031 box27688_10_gram23_run0_eq (box27688_10_gram23_run32_eq)

def box27688_10_gram23 : Tree 12 := .close 40 0x7321321071b991b732a5b1a521a5a152532152b6b276b573b2735273b173917376b27532b3719740b39752b6b1a575a3b573b273b173907375a19740b397a17321739073403132709740a38743717031
private theorem box27688_10_gram23_checked : box27688_10_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram23_run (by decide +kernel)

private def box27688_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram22_right.bind (run row27688Orientation.signs 18 0x327575a352737532537152b6b5a375a3b573b27375a13270b397a387a187817332717031))).map Grid.toRows)
private def box27688_10_gram24_run0 : Option (Grid 12) := box27688_10_gram24_run0Rows.map Grid.ofRows
private theorem box27688_10_gram24_run0_eq : (box27688_10_gram22_right.bind (run row27688Orientation.signs 18 0x327575a352737532537152b6b5a375a3b573b27375a13270b397a387a187817332717031)) = box27688_10_gram24_run0 := by decide +kernel

private theorem box27688_10_gram24_run : box27688_10_gram22_right.bind (run row27688Orientation.signs 18 0x327575a352737532537152b6b5a375a3b573b27375a13270b397a387a187817332717031) = box27688_10_gram24_run0 :=
  box27688_10_gram24_run0_eq

def box27688_10_gram24 : Tree 12 := .close 18 0x327575a352737532537152b6b5a375a3b573b27375a13270b397a387a187817332717031
private theorem box27688_10_gram24_checked : box27688_10_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram24_run (by decide +kernel)

def box27688_10_gram22 : Tree 12 := .split 7 0xb193b39797404031914343717031 3 7 (33945616369221) box27688_10_gram23 box27688_10_gram24
private theorem box27688_10_gram22_checked : box27688_10_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram22_run box27688_10_gram22_left_eq box27688_10_gram22_right_eq box27688_10_gram23_checked box27688_10_gram24_checked

private def box27688_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram21_right.bind (run row27688Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27688_10_gram25_run0 : Option (Grid 12) := box27688_10_gram25_run0Rows.map Grid.ofRows
private theorem box27688_10_gram25_run0_eq : (box27688_10_gram21_right.bind (run row27688Orientation.signs 2 0x40314371)) = box27688_10_gram25_run0 := by decide +kernel

private theorem box27688_10_gram25_run : box27688_10_gram21_right.bind (run row27688Orientation.signs 2 0x40314371) = box27688_10_gram25_run0 :=
  box27688_10_gram25_run0_eq

private def box27688_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram25_run0 0 0 3 7 (33945616369221) false).map Grid.toRows)
private def box27688_10_gram25_left : Option (Grid 12) := box27688_10_gram25_leftRows.map Grid.ofRows
private theorem box27688_10_gram25_left_eq : splitChild? row27688Orientation.signs box27688_10_gram25_run0 0 0 3 7 (33945616369221) false = box27688_10_gram25_left := by decide +kernel

private def box27688_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram25_run0 0 0 3 7 (33945616369221) true).map Grid.toRows)
private def box27688_10_gram25_right : Option (Grid 12) := box27688_10_gram25_rightRows.map Grid.ofRows
private theorem box27688_10_gram25_right_eq : splitChild? row27688Orientation.signs box27688_10_gram25_run0 0 0 3 7 (33945616369221) true = box27688_10_gram25_right := by decide +kernel

private def box27688_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram25_left.bind (run row27688Orientation.signs 32 0x734143b9b471b371b1a5b173a152b39752b6b573b273b3719740b397b1a5b193b5735273907397409140a287b37575a38273a1732173907375a1403132709740a387a187914343717031))).map Grid.toRows)
private def box27688_10_gram26_run0 : Option (Grid 12) := box27688_10_gram26_run0Rows.map Grid.ofRows
private theorem box27688_10_gram26_run0_eq : (box27688_10_gram25_left.bind (run row27688Orientation.signs 32 0x734143b9b471b371b1a5b173a152b39752b6b573b273b3719740b397b1a5b193b5735273907397409140a287b37575a38273a1732173907375a1403132709740a387a187914343717031)) = box27688_10_gram26_run0 := by decide +kernel

private def box27688_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram26_run0.bind (run row27688Orientation.signs 5 0x734143b9b471b371b1a5))).map Grid.toRows)
private def box27688_10_gram26_run32 : Option (Grid 12) := box27688_10_gram26_run32Rows.map Grid.ofRows
private theorem box27688_10_gram26_run32_eq : (box27688_10_gram26_run0.bind (run row27688Orientation.signs 5 0x734143b9b471b371b1a5)) = box27688_10_gram26_run32 := by decide +kernel

private theorem box27688_10_gram26_run : box27688_10_gram25_left.bind (run row27688Orientation.signs 37 0x734143b9b471b371b1a5b173a152b39752b6b573b273b3719740b397b1a5b193b5735273907397409140a287b37575a38273a1732173907375a1403132709740a387a187914343717031) = box27688_10_gram26_run32 :=
  run_from_eq row27688Orientation.signs 32 5 0x734143b9b471b371b1a5b173a152b39752b6b573b273b3719740b397b1a5b193b5735273907397409140a287b37575a38273a1732173907375a1403132709740a387a187914343717031 box27688_10_gram26_run0_eq (box27688_10_gram26_run32_eq)

def box27688_10_gram26 : Tree 12 := .close 37 0x734143b9b471b371b1a5b173a152b39752b6b573b273b3719740b397b1a5b193b5735273907397409140a287b37575a38273a1732173907375a1403132709740a387a187914343717031
private theorem box27688_10_gram26_checked : box27688_10_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram26_run (by decide +kernel)

private def box27688_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram25_right.bind (run row27688Orientation.signs 12 0x52b6b573b2735273b39775a3974040313270a38743717031))).map Grid.toRows)
private def box27688_10_gram27_run0 : Option (Grid 12) := box27688_10_gram27_run0Rows.map Grid.ofRows
private theorem box27688_10_gram27_run0_eq : (box27688_10_gram25_right.bind (run row27688Orientation.signs 12 0x52b6b573b2735273b39775a3974040313270a38743717031)) = box27688_10_gram27_run0 := by decide +kernel

private theorem box27688_10_gram27_run : box27688_10_gram25_right.bind (run row27688Orientation.signs 12 0x52b6b573b2735273b39775a3974040313270a38743717031) = box27688_10_gram27_run0 :=
  box27688_10_gram27_run0_eq

def box27688_10_gram27 : Tree 12 := .close 12 0x52b6b573b2735273b39775a3974040313270a38743717031
private theorem box27688_10_gram27_checked : box27688_10_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram27_run (by decide +kernel)

def box27688_10_gram25 : Tree 12 := .split 2 0x40314371 3 7 (33945616369221) box27688_10_gram26 box27688_10_gram27
private theorem box27688_10_gram25_checked : box27688_10_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram25_run box27688_10_gram25_left_eq box27688_10_gram25_right_eq box27688_10_gram26_checked box27688_10_gram27_checked

def box27688_10_gram21 : Tree 12 := .split 0 0x0 1 7 (-103645249932293) box27688_10_gram22 box27688_10_gram25
private theorem box27688_10_gram21_checked : box27688_10_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram21_run box27688_10_gram21_left_eq box27688_10_gram21_right_eq box27688_10_gram22_checked box27688_10_gram25_checked

private def box27688_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram20_right.bind (run row27688Orientation.signs 5 0x75a3a387508380737031))).map Grid.toRows)
private def box27688_10_gram28_run0 : Option (Grid 12) := box27688_10_gram28_run0Rows.map Grid.ofRows
private theorem box27688_10_gram28_run0_eq : (box27688_10_gram20_right.bind (run row27688Orientation.signs 5 0x75a3a387508380737031)) = box27688_10_gram28_run0 := by decide +kernel

private theorem box27688_10_gram28_run : box27688_10_gram20_right.bind (run row27688Orientation.signs 5 0x75a3a387508380737031) = box27688_10_gram28_run0 :=
  box27688_10_gram28_run0_eq

private def box27688_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram28_run0 0 0 1 7 (-103645249932293) false).map Grid.toRows)
private def box27688_10_gram28_left : Option (Grid 12) := box27688_10_gram28_leftRows.map Grid.ofRows
private theorem box27688_10_gram28_left_eq : splitChild? row27688Orientation.signs box27688_10_gram28_run0 0 0 1 7 (-103645249932293) false = box27688_10_gram28_left := by decide +kernel

private def box27688_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram28_run0 0 0 1 7 (-103645249932293) true).map Grid.toRows)
private def box27688_10_gram28_right : Option (Grid 12) := box27688_10_gram28_rightRows.map Grid.ofRows
private theorem box27688_10_gram28_right_eq : splitChild? row27688Orientation.signs box27688_10_gram28_run0 0 0 1 7 (-103645249932293) true = box27688_10_gram28_right := by decide +kernel

private def box27688_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram28_left.bind (run row27688Orientation.signs 11 0x87a575a3857373a885a7a387a37575a3537173517531))).map Grid.toRows)
private def box27688_10_gram29_run0 : Option (Grid 12) := box27688_10_gram29_run0Rows.map Grid.ofRows
private theorem box27688_10_gram29_run0_eq : (box27688_10_gram28_left.bind (run row27688Orientation.signs 11 0x87a575a3857373a885a7a387a37575a3537173517531)) = box27688_10_gram29_run0 := by decide +kernel

private theorem box27688_10_gram29_run : box27688_10_gram28_left.bind (run row27688Orientation.signs 11 0x87a575a3857373a885a7a387a37575a3537173517531) = box27688_10_gram29_run0 :=
  box27688_10_gram29_run0_eq

def box27688_10_gram29 : Tree 12 := .close 11 0x87a575a3857373a885a7a387a37575a3537173517531
private theorem box27688_10_gram29_checked : box27688_10_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram29_run (by decide +kernel)

private def box27688_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram28_right.bind (run row27688Orientation.signs 7 0x9740705150314031537143717031))).map Grid.toRows)
private def box27688_10_gram30_run0 : Option (Grid 12) := box27688_10_gram30_run0Rows.map Grid.ofRows
private theorem box27688_10_gram30_run0_eq : (box27688_10_gram28_right.bind (run row27688Orientation.signs 7 0x9740705150314031537143717031)) = box27688_10_gram30_run0 := by decide +kernel

private theorem box27688_10_gram30_run : box27688_10_gram28_right.bind (run row27688Orientation.signs 7 0x9740705150314031537143717031) = box27688_10_gram30_run0 :=
  box27688_10_gram30_run0_eq

private def box27688_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram30_run0 0 0 3 7 (53025411379165) false).map Grid.toRows)
private def box27688_10_gram30_left : Option (Grid 12) := box27688_10_gram30_leftRows.map Grid.ofRows
private theorem box27688_10_gram30_left_eq : splitChild? row27688Orientation.signs box27688_10_gram30_run0 0 0 3 7 (53025411379165) false = box27688_10_gram30_left := by decide +kernel

private def box27688_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram30_run0 0 0 3 7 (53025411379165) true).map Grid.toRows)
private def box27688_10_gram30_right : Option (Grid 12) := box27688_10_gram30_rightRows.map Grid.ofRows
private theorem box27688_10_gram30_right_eq : splitChild? row27688Orientation.signs box27688_10_gram30_run0 0 0 3 7 (53025411379165) true = box27688_10_gram30_right := by decide +kernel

private def box27688_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram30_left.bind (run row27688Orientation.signs 10 0x52b6b573b27352733270b397b37575a3b5737031))).map Grid.toRows)
private def box27688_10_gram31_run0 : Option (Grid 12) := box27688_10_gram31_run0Rows.map Grid.ofRows
private theorem box27688_10_gram31_run0_eq : (box27688_10_gram30_left.bind (run row27688Orientation.signs 10 0x52b6b573b27352733270b397b37575a3b5737031)) = box27688_10_gram31_run0 := by decide +kernel

private theorem box27688_10_gram31_run : box27688_10_gram30_left.bind (run row27688Orientation.signs 10 0x52b6b573b27352733270b397b37575a3b5737031) = box27688_10_gram31_run0 :=
  box27688_10_gram31_run0_eq

def box27688_10_gram31 : Tree 12 := .close 10 0x52b6b573b27352733270b397b37575a3b5737031
private theorem box27688_10_gram31_checked : box27688_10_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram31_run (by decide +kernel)

private def box27688_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram30_right.bind (run row27688Orientation.signs 17 0x52b6b5a3b2735273327075a885a7b3a753a7a387b3a575a3b5738573705175317031))).map Grid.toRows)
private def box27688_10_gram32_run0 : Option (Grid 12) := box27688_10_gram32_run0Rows.map Grid.ofRows
private theorem box27688_10_gram32_run0_eq : (box27688_10_gram30_right.bind (run row27688Orientation.signs 17 0x52b6b5a3b2735273327075a885a7b3a753a7a387b3a575a3b5738573705175317031)) = box27688_10_gram32_run0 := by decide +kernel

private theorem box27688_10_gram32_run : box27688_10_gram30_right.bind (run row27688Orientation.signs 17 0x52b6b5a3b2735273327075a885a7b3a753a7a387b3a575a3b5738573705175317031) = box27688_10_gram32_run0 :=
  box27688_10_gram32_run0_eq

def box27688_10_gram32 : Tree 12 := .close 17 0x52b6b5a3b2735273327075a885a7b3a753a7a387b3a575a3b5738573705175317031
private theorem box27688_10_gram32_checked : box27688_10_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram32_run (by decide +kernel)

def box27688_10_gram30 : Tree 12 := .split 7 0x9740705150314031537143717031 3 7 (53025411379165) box27688_10_gram31 box27688_10_gram32
private theorem box27688_10_gram30_checked : box27688_10_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram30_run box27688_10_gram30_left_eq box27688_10_gram30_right_eq box27688_10_gram31_checked box27688_10_gram32_checked

def box27688_10_gram28 : Tree 12 := .split 5 0x75a3a387508380737031 1 7 (-103645249932293) box27688_10_gram29 box27688_10_gram30
private theorem box27688_10_gram28_checked : box27688_10_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram28_run box27688_10_gram28_left_eq box27688_10_gram28_right_eq box27688_10_gram29_checked box27688_10_gram30_checked

def box27688_10_gram20 : Tree 12 := .split 0 0x0 3 7 (43485513874193) box27688_10_gram21 box27688_10_gram28
private theorem box27688_10_gram20_checked : box27688_10_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram20_run box27688_10_gram20_left_eq box27688_10_gram20_right_eq box27688_10_gram21_checked box27688_10_gram28_checked

private def box27688_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram19_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27688_10_gram33_run0 : Option (Grid 12) := box27688_10_gram33_run0Rows.map Grid.ofRows
private theorem box27688_10_gram33_run0_eq : (box27688_10_gram19_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_10_gram33_run0 := by decide +kernel

private theorem box27688_10_gram33_run : box27688_10_gram19_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_10_gram33_run0 :=
  box27688_10_gram33_run0_eq

private def box27688_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram33_run0 0 0 3 7 (43485513874193) false).map Grid.toRows)
private def box27688_10_gram33_left : Option (Grid 12) := box27688_10_gram33_leftRows.map Grid.ofRows
private theorem box27688_10_gram33_left_eq : splitChild? row27688Orientation.signs box27688_10_gram33_run0 0 0 3 7 (43485513874193) false = box27688_10_gram33_left := by decide +kernel

private def box27688_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram33_run0 0 0 3 7 (43485513874193) true).map Grid.toRows)
private def box27688_10_gram33_right : Option (Grid 12) := box27688_10_gram33_rightRows.map Grid.ofRows
private theorem box27688_10_gram33_right_eq : splitChild? row27688Orientation.signs box27688_10_gram33_run0 0 0 3 7 (43485513874193) true = box27688_10_gram33_right := by decide +kernel

private def box27688_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram33_left.bind (run row27688Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27688_10_gram34_run0 : Option (Grid 12) := box27688_10_gram34_run0Rows.map Grid.ofRows
private theorem box27688_10_gram34_run0_eq : (box27688_10_gram33_left.bind (run row27688Orientation.signs 2 0x75a3a387)) = box27688_10_gram34_run0 := by decide +kernel

private theorem box27688_10_gram34_run : box27688_10_gram33_left.bind (run row27688Orientation.signs 2 0x75a3a387) = box27688_10_gram34_run0 :=
  box27688_10_gram34_run0_eq

private def box27688_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram34_run0 0 0 1 7 (-81005383912853) false).map Grid.toRows)
private def box27688_10_gram34_left : Option (Grid 12) := box27688_10_gram34_leftRows.map Grid.ofRows
private theorem box27688_10_gram34_left_eq : splitChild? row27688Orientation.signs box27688_10_gram34_run0 0 0 1 7 (-81005383912853) false = box27688_10_gram34_left := by decide +kernel

private def box27688_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram34_run0 0 0 1 7 (-81005383912853) true).map Grid.toRows)
private def box27688_10_gram34_right : Option (Grid 12) := box27688_10_gram34_rightRows.map Grid.ofRows
private theorem box27688_10_gram34_right_eq : splitChild? row27688Orientation.signs box27688_10_gram34_run0 0 0 1 7 (-81005383912853) true = box27688_10_gram34_right := by decide +kernel

private theorem box27688_10_gram35_run : box27688_10_gram34_left.bind (run row27688Orientation.signs 0 0x0) = box27688_10_gram34_left :=
  run_from_zero row27688Orientation.signs 0 box27688_10_gram34_left

private def box27688_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram34_left 0 0 3 7 (33945616369221) false).map Grid.toRows)
private def box27688_10_gram35_left : Option (Grid 12) := box27688_10_gram35_leftRows.map Grid.ofRows
private theorem box27688_10_gram35_left_eq : splitChild? row27688Orientation.signs box27688_10_gram34_left 0 0 3 7 (33945616369221) false = box27688_10_gram35_left := by decide +kernel

private def box27688_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram34_left 0 0 3 7 (33945616369221) true).map Grid.toRows)
private def box27688_10_gram35_right : Option (Grid 12) := box27688_10_gram35_rightRows.map Grid.ofRows
private theorem box27688_10_gram35_right_eq : splitChild? row27688Orientation.signs box27688_10_gram34_left 0 0 3 7 (33945616369221) true = box27688_10_gram35_right := by decide +kernel

private def box27688_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram35_left.bind (run row27688Orientation.signs 14 0xb173b371b1a5b573a17375814031b0a7a387a187a087817343717031))).map Grid.toRows)
private def box27688_10_gram36_run0 : Option (Grid 12) := box27688_10_gram36_run0Rows.map Grid.ofRows
private theorem box27688_10_gram36_run0_eq : (box27688_10_gram35_left.bind (run row27688Orientation.signs 14 0xb173b371b1a5b573a17375814031b0a7a387a187a087817343717031)) = box27688_10_gram36_run0 := by decide +kernel

private theorem box27688_10_gram36_run : box27688_10_gram35_left.bind (run row27688Orientation.signs 14 0xb173b371b1a5b573a17375814031b0a7a387a187a087817343717031) = box27688_10_gram36_run0 :=
  box27688_10_gram36_run0_eq

private def box27688_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram36_run0 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27688_10_gram36_left : Option (Grid 12) := box27688_10_gram36_leftRows.map Grid.ofRows
private theorem box27688_10_gram36_left_eq : splitChild? row27688Orientation.signs box27688_10_gram36_run0 0 0 1 7 (-86665350417713) false = box27688_10_gram36_left := by decide +kernel

private def box27688_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram36_run0 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27688_10_gram36_right : Option (Grid 12) := box27688_10_gram36_rightRows.map Grid.ofRows
private theorem box27688_10_gram36_right_eq : splitChild? row27688Orientation.signs box27688_10_gram36_run0 0 0 1 7 (-86665350417713) true = box27688_10_gram36_right := by decide +kernel

private def box27688_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram36_left.bind (run row27688Orientation.signs 24 0xa152a25152b6b573b2735273b397a287b394217375a1b490827032709740a187b493b07380739043b371537143717031))).map Grid.toRows)
private def box27688_10_gram37_run0 : Option (Grid 12) := box27688_10_gram37_run0Rows.map Grid.ofRows
private theorem box27688_10_gram37_run0_eq : (box27688_10_gram36_left.bind (run row27688Orientation.signs 24 0xa152a25152b6b573b2735273b397a287b394217375a1b490827032709740a187b493b07380739043b371537143717031)) = box27688_10_gram37_run0 := by decide +kernel

private theorem box27688_10_gram37_run : box27688_10_gram36_left.bind (run row27688Orientation.signs 24 0xa152a25152b6b573b2735273b397a287b394217375a1b490827032709740a187b493b07380739043b371537143717031) = box27688_10_gram37_run0 :=
  box27688_10_gram37_run0_eq

def box27688_10_gram37 : Tree 12 := .close 24 0xa152a25152b6b573b2735273b397a287b394217375a1b490827032709740a187b493b07380739043b371537143717031
private theorem box27688_10_gram37_checked : box27688_10_gram37.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram37_run (by decide +kernel)

private def box27688_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram36_right.bind (run row27688Orientation.signs 32 0xa52152b621a5a175b573b2737532b39752b6b573b273b37153719740b397b197a287b394827352732173904375a197414031b490827032709740a187b1a5b493a173b073807391439043b37143717031))).map Grid.toRows)
private def box27688_10_gram38_run0 : Option (Grid 12) := box27688_10_gram38_run0Rows.map Grid.ofRows
private theorem box27688_10_gram38_run0_eq : (box27688_10_gram36_right.bind (run row27688Orientation.signs 32 0xa52152b621a5a175b573b2737532b39752b6b573b273b37153719740b397b197a287b394827352732173904375a197414031b490827032709740a187b1a5b493a173b073807391439043b37143717031)) = box27688_10_gram38_run0 := by decide +kernel

private def box27688_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram38_run0.bind (run row27688Orientation.signs 8 0xa52152b621a5a175b573b2737532b397))).map Grid.toRows)
private def box27688_10_gram38_run32 : Option (Grid 12) := box27688_10_gram38_run32Rows.map Grid.ofRows
private theorem box27688_10_gram38_run32_eq : (box27688_10_gram38_run0.bind (run row27688Orientation.signs 8 0xa52152b621a5a175b573b2737532b397)) = box27688_10_gram38_run32 := by decide +kernel

private theorem box27688_10_gram38_run : box27688_10_gram36_right.bind (run row27688Orientation.signs 40 0xa52152b621a5a175b573b2737532b39752b6b573b273b37153719740b397b197a287b394827352732173904375a197414031b490827032709740a187b1a5b493a173b073807391439043b37143717031) = box27688_10_gram38_run32 :=
  run_from_eq row27688Orientation.signs 32 8 0xa52152b621a5a175b573b2737532b39752b6b573b273b37153719740b397b197a287b394827352732173904375a197414031b490827032709740a187b1a5b493a173b073807391439043b37143717031 box27688_10_gram38_run0_eq (box27688_10_gram38_run32_eq)

def box27688_10_gram38 : Tree 12 := .close 40 0xa52152b621a5a175b573b2737532b39752b6b573b273b37153719740b397b197a287b394827352732173904375a197414031b490827032709740a187b1a5b493a173b073807391439043b37143717031
private theorem box27688_10_gram38_checked : box27688_10_gram38.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram38_run (by decide +kernel)

def box27688_10_gram36 : Tree 12 := .split 14 0xb173b371b1a5b573a17375814031b0a7a387a187a087817343717031 1 7 (-86665350417713) box27688_10_gram37 box27688_10_gram38
private theorem box27688_10_gram36_checked : box27688_10_gram36.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram36_run box27688_10_gram36_left_eq box27688_10_gram36_right_eq box27688_10_gram37_checked box27688_10_gram38_checked

private def box27688_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram35_right.bind (run row27688Orientation.signs 32 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273b073b072b5626352763275325371a9b0974063b9b39752b6b375b26596a375a390a3b573b2735273b072b562753296715371a9b0974063b952b6a675b375b26575a390a3b573b273527376b2b072b5626352753296715371a9b052b6b375b26575a3b573b2735273b073a65376b2b07263527532537152b6b375b265b573b2736152753252b6b37575a3b573b27352735371b397b37575a3b5735371b3a9b37575a3a940a47197409140a1732173a073637240313270a387a087914343717031))).map Grid.toRows)
private def box27688_10_gram39_run0 : Option (Grid 12) := box27688_10_gram39_run0Rows.map Grid.ofRows
private theorem box27688_10_gram39_run0_eq : (box27688_10_gram35_right.bind (run row27688Orientation.signs 32 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273b073b072b5626352763275325371a9b0974063b9b39752b6b375b26596a375a390a3b573b2735273b072b562753296715371a9b0974063b952b6a675b375b26575a390a3b573b273527376b2b072b5626352753296715371a9b052b6b375b26575a3b573b2735273b073a65376b2b07263527532537152b6b375b265b573b2736152753252b6b37575a3b573b27352735371b397b37575a3b5735371b3a9b37575a3a940a47197409140a1732173a073637240313270a387a087914343717031)) = box27688_10_gram39_run0 := by decide +kernel

private def box27688_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram39_run0.bind (run row27688Orientation.signs 32 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273b073b072b5626352763275325371a9b0974063b9b39752b6b375b26596a375a390a3b573b2735273b072b562753296715371a9b0974063b952b6a675b375b26575a390a3b573b273527376b2b072b5626352753296715371a9b052b6b375b26575a3b573b2735273b073a65376b2b07263527532537152b6b375b265b573b273))).map Grid.toRows)
private def box27688_10_gram39_run32 : Option (Grid 12) := box27688_10_gram39_run32Rows.map Grid.ofRows
private theorem box27688_10_gram39_run32_eq : (box27688_10_gram39_run0.bind (run row27688Orientation.signs 32 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273b073b072b5626352763275325371a9b0974063b9b39752b6b375b26596a375a390a3b573b2735273b072b562753296715371a9b0974063b952b6a675b375b26575a390a3b573b273527376b2b072b5626352753296715371a9b052b6b375b26575a3b573b2735273b073a65376b2b07263527532537152b6b375b265b573b273)) = box27688_10_gram39_run32 := by decide +kernel

private def box27688_10_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram39_run32.bind (run row27688Orientation.signs 32 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273b073b072b5626352763275325371a9b0974063b9b39752b6b375b26596a375a390a3b573b2735273b072b562753296715371a9b0974063b952b6a675b375b265))).map Grid.toRows)
private def box27688_10_gram39_run64 : Option (Grid 12) := box27688_10_gram39_run64Rows.map Grid.ofRows
private theorem box27688_10_gram39_run64_eq : (box27688_10_gram39_run32.bind (run row27688Orientation.signs 32 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273b073b072b5626352763275325371a9b0974063b9b39752b6b375b26596a375a390a3b573b2735273b072b562753296715371a9b0974063b952b6a675b375b265)) = box27688_10_gram39_run64 := by decide +kernel

private def box27688_10_gram39_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram39_run64.bind (run row27688Orientation.signs 28 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273))).map Grid.toRows)
private def box27688_10_gram39_run96 : Option (Grid 12) := box27688_10_gram39_run96Rows.map Grid.ofRows
private theorem box27688_10_gram39_run96_eq : (box27688_10_gram39_run64.bind (run row27688Orientation.signs 28 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273)) = box27688_10_gram39_run96 := by decide +kernel

private theorem box27688_10_gram39_run : box27688_10_gram35_right.bind (run row27688Orientation.signs 124 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273b073b072b5626352763275325371a9b0974063b9b39752b6b375b26596a375a390a3b573b2735273b072b562753296715371a9b0974063b952b6a675b375b26575a390a3b573b273527376b2b072b5626352753296715371a9b052b6b375b26575a3b573b2735273b073a65376b2b07263527532537152b6b375b265b573b2736152753252b6b37575a3b573b27352735371b397b37575a3b5735371b3a9b37575a3a940a47197409140a1732173a073637240313270a387a087914343717031) = box27688_10_gram39_run96 :=
  run_from_eq row27688Orientation.signs 32 92 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273b073b072b5626352763275325371a9b0974063b9b39752b6b375b26596a375a390a3b573b2735273b072b562753296715371a9b0974063b952b6a675b375b26575a390a3b573b273527376b2b072b5626352753296715371a9b052b6b375b26575a3b573b2735273b073a65376b2b07263527532537152b6b375b265b573b2736152753252b6b37575a3b573b27352735371b397b37575a3b5735371b3a9b37575a3a940a47197409140a1732173a073637240313270a387a087914343717031 box27688_10_gram39_run0_eq (run_from_eq row27688Orientation.signs 32 60 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273b073b072b5626352763275325371a9b0974063b9b39752b6b375b26596a375a390a3b573b2735273b072b562753296715371a9b0974063b952b6a675b375b26575a390a3b573b273527376b2b072b5626352753296715371a9b052b6b375b26575a3b573b2735273b073a65376b2b07263527532537152b6b375b265b573b273 box27688_10_gram39_run32_eq (run_from_eq row27688Orientation.signs 32 28 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273b073b072b5626352763275325371a9b0974063b9b39752b6b375b26596a375a390a3b573b2735273b072b562753296715371a9b0974063b952b6a675b375b265 box27688_10_gram39_run64_eq (box27688_10_gram39_run96_eq)))

private def box27688_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram39_run96 0 0 1 7 (-86665350417713) false).map Grid.toRows)
private def box27688_10_gram39_left : Option (Grid 12) := box27688_10_gram39_leftRows.map Grid.ofRows
private theorem box27688_10_gram39_left_eq : splitChild? row27688Orientation.signs box27688_10_gram39_run96 0 0 1 7 (-86665350417713) false = box27688_10_gram39_left := by decide +kernel

private def box27688_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram39_run96 0 0 1 7 (-86665350417713) true).map Grid.toRows)
private def box27688_10_gram39_right : Option (Grid 12) := box27688_10_gram39_rightRows.map Grid.ofRows
private theorem box27688_10_gram39_right_eq : splitChild? row27688Orientation.signs box27688_10_gram39_run96 0 0 1 7 (-86665350417713) true = box27688_10_gram39_right := by decide +kernel

private def box27688_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram39_left.bind (run row27688Orientation.signs 3 0x1063607276b1))).map Grid.toRows)
private def box27688_10_gram40_run0 : Option (Grid 12) := box27688_10_gram40_run0Rows.map Grid.ofRows
private theorem box27688_10_gram40_run0_eq : (box27688_10_gram39_left.bind (run row27688Orientation.signs 3 0x1063607276b1)) = box27688_10_gram40_run0 := by decide +kernel

private theorem box27688_10_gram40_run : box27688_10_gram39_left.bind (run row27688Orientation.signs 3 0x1063607276b1) = box27688_10_gram40_run0 :=
  box27688_10_gram40_run0_eq

def box27688_10_gram40 : Tree 12 := .close 3 0x1063607276b1
private theorem box27688_10_gram40_checked : box27688_10_gram40.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram40_run (by decide +kernel)

private def box27688_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram39_right.bind (run row27688Orientation.signs 4 0x706276b170316031))).map Grid.toRows)
private def box27688_10_gram41_run0 : Option (Grid 12) := box27688_10_gram41_run0Rows.map Grid.ofRows
private theorem box27688_10_gram41_run0_eq : (box27688_10_gram39_right.bind (run row27688Orientation.signs 4 0x706276b170316031)) = box27688_10_gram41_run0 := by decide +kernel

private theorem box27688_10_gram41_run : box27688_10_gram39_right.bind (run row27688Orientation.signs 4 0x706276b170316031) = box27688_10_gram41_run0 :=
  box27688_10_gram41_run0_eq

def box27688_10_gram41 : Tree 12 := .close 4 0x706276b170316031
private theorem box27688_10_gram41_checked : box27688_10_gram41.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram41_run (by decide +kernel)

def box27688_10_gram39 : Tree 12 := .split 124 0x63b996b761b7b397b376b17661a56375b17496a3a673a653635276325371a9b0b490974063b9b39752b6b37575a390a39673b573b2735273b073b072b5626352763275325371a9b0974063b9b39752b6b375b26596a375a390a3b573b2735273b072b562753296715371a9b0974063b952b6a675b375b26575a390a3b573b273527376b2b072b5626352753296715371a9b052b6b375b26575a3b573b2735273b073a65376b2b07263527532537152b6b375b265b573b2736152753252b6b37575a3b573b27352735371b397b37575a3b5735371b3a9b37575a3a940a47197409140a1732173a073637240313270a387a087914343717031 1 7 (-86665350417713) box27688_10_gram40 box27688_10_gram41
private theorem box27688_10_gram39_checked : box27688_10_gram39.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram39_run box27688_10_gram39_left_eq box27688_10_gram39_right_eq box27688_10_gram40_checked box27688_10_gram41_checked

def box27688_10_gram35 : Tree 12 := .split 0 0x0 3 7 (33945616369221) box27688_10_gram36 box27688_10_gram39
private theorem box27688_10_gram35_checked : box27688_10_gram35.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram35_run box27688_10_gram35_left_eq box27688_10_gram35_right_eq box27688_10_gram36_checked box27688_10_gram39_checked

private def box27688_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram34_right.bind (run row27688Orientation.signs 12 0x53717581b4a875a1a4714031b0a7a187a087a17343717031))).map Grid.toRows)
private def box27688_10_gram42_run0 : Option (Grid 12) := box27688_10_gram42_run0Rows.map Grid.ofRows
private theorem box27688_10_gram42_run0_eq : (box27688_10_gram34_right.bind (run row27688Orientation.signs 12 0x53717581b4a875a1a4714031b0a7a187a087a17343717031)) = box27688_10_gram42_run0 := by decide +kernel

private theorem box27688_10_gram42_run : box27688_10_gram34_right.bind (run row27688Orientation.signs 12 0x53717581b4a875a1a4714031b0a7a187a087a17343717031) = box27688_10_gram42_run0 :=
  box27688_10_gram42_run0_eq

private def box27688_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram42_run0 0 0 3 7 (33945616369221) false).map Grid.toRows)
private def box27688_10_gram42_left : Option (Grid 12) := box27688_10_gram42_leftRows.map Grid.ofRows
private theorem box27688_10_gram42_left_eq : splitChild? row27688Orientation.signs box27688_10_gram42_run0 0 0 3 7 (33945616369221) false = box27688_10_gram42_left := by decide +kernel

private def box27688_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram42_run0 0 0 3 7 (33945616369221) true).map Grid.toRows)
private def box27688_10_gram42_right : Option (Grid 12) := box27688_10_gram42_rightRows.map Grid.ofRows
private theorem box27688_10_gram42_right_eq : splitChild? row27688Orientation.signs box27688_10_gram42_run0 0 0 3 7 (33945616369221) true = box27688_10_gram42_right := by decide +kernel

private def box27688_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram42_left.bind (run row27688Orientation.signs 32 0xb1a5b394b173b073b571b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b394b073b571b371b490b173b073b371b1a5b173a173b3714031a387b1a5b57343717031))).map Grid.toRows)
private def box27688_10_gram43_run0 : Option (Grid 12) := box27688_10_gram43_run0Rows.map Grid.ofRows
private theorem box27688_10_gram43_run0_eq : (box27688_10_gram42_left.bind (run row27688Orientation.signs 32 0xb1a5b394b173b073b571b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b394b073b571b371b490b173b073b371b1a5b173a173b3714031a387b1a5b57343717031)) = box27688_10_gram43_run0 := by decide +kernel

private def box27688_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram43_run0.bind (run row27688Orientation.signs 18 0xb1a5b394b173b073b571b371b490b1a5b394b173b073b571b371b490b394b173b073b371))).map Grid.toRows)
private def box27688_10_gram43_run32 : Option (Grid 12) := box27688_10_gram43_run32Rows.map Grid.ofRows
private theorem box27688_10_gram43_run32_eq : (box27688_10_gram43_run0.bind (run row27688Orientation.signs 18 0xb1a5b394b173b073b571b371b490b1a5b394b173b073b571b371b490b394b173b073b371)) = box27688_10_gram43_run32 := by decide +kernel

private theorem box27688_10_gram43_run : box27688_10_gram42_left.bind (run row27688Orientation.signs 50 0xb1a5b394b173b073b571b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b394b073b571b371b490b173b073b371b1a5b173a173b3714031a387b1a5b57343717031) = box27688_10_gram43_run32 :=
  run_from_eq row27688Orientation.signs 32 18 0xb1a5b394b173b073b571b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b394b073b571b371b490b173b073b371b1a5b173a173b3714031a387b1a5b57343717031 box27688_10_gram43_run0_eq (box27688_10_gram43_run32_eq)

private def box27688_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram43_run32 0 0 1 7 (-75345417407993) false).map Grid.toRows)
private def box27688_10_gram43_left : Option (Grid 12) := box27688_10_gram43_leftRows.map Grid.ofRows
private theorem box27688_10_gram43_left_eq : splitChild? row27688Orientation.signs box27688_10_gram43_run32 0 0 1 7 (-75345417407993) false = box27688_10_gram43_left := by decide +kernel

private def box27688_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram43_run32 0 0 1 7 (-75345417407993) true).map Grid.toRows)
private def box27688_10_gram43_right : Option (Grid 12) := box27688_10_gram43_rightRows.map Grid.ofRows
private theorem box27688_10_gram43_right_eq : splitChild? row27688Orientation.signs box27688_10_gram43_run32 0 0 1 7 (-75345417407993) true = box27688_10_gram43_right := by decide +kernel

private def box27688_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram43_left.bind (run row27688Orientation.signs 32 0xa25152b621a5a175b573b2737532b3715371a28752b6b1a5b394b194b573b27382735273217375a1b3715371b49082703270a187b1a5b394b194a1738173b07380739143904375a1b37143717031b490))).map Grid.toRows)
private def box27688_10_gram44_run0 : Option (Grid 12) := box27688_10_gram44_run0Rows.map Grid.ofRows
private theorem box27688_10_gram44_run0_eq : (box27688_10_gram43_left.bind (run row27688Orientation.signs 32 0xa25152b621a5a175b573b2737532b3715371a28752b6b1a5b394b194b573b27382735273217375a1b3715371b49082703270a187b1a5b394b194a1738173b07380739143904375a1b37143717031b490)) = box27688_10_gram44_run0 := by decide +kernel

private def box27688_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram44_run0.bind (run row27688Orientation.signs 8 0xa25152b621a5a175b573b2737532b371))).map Grid.toRows)
private def box27688_10_gram44_run32 : Option (Grid 12) := box27688_10_gram44_run32Rows.map Grid.ofRows
private theorem box27688_10_gram44_run32_eq : (box27688_10_gram44_run0.bind (run row27688Orientation.signs 8 0xa25152b621a5a175b573b2737532b371)) = box27688_10_gram44_run32 := by decide +kernel

private theorem box27688_10_gram44_run : box27688_10_gram43_left.bind (run row27688Orientation.signs 40 0xa25152b621a5a175b573b2737532b3715371a28752b6b1a5b394b194b573b27382735273217375a1b3715371b49082703270a187b1a5b394b194a1738173b07380739143904375a1b37143717031b490) = box27688_10_gram44_run32 :=
  run_from_eq row27688Orientation.signs 32 8 0xa25152b621a5a175b573b2737532b3715371a28752b6b1a5b394b194b573b27382735273217375a1b3715371b49082703270a187b1a5b394b194a1738173b07380739143904375a1b37143717031b490 box27688_10_gram44_run0_eq (box27688_10_gram44_run32_eq)

def box27688_10_gram44 : Tree 12 := .close 40 0xa25152b621a5a175b573b2737532b3715371a28752b6b1a5b394b194b573b27382735273217375a1b3715371b49082703270a187b1a5b394b194a1738173b07380739143904375a1b37143717031b490
private theorem box27688_10_gram44_checked : box27688_10_gram44.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram44_run (by decide +kernel)

private def box27688_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram43_right.bind (run row27688Orientation.signs 21 0xa152a28752b6b573b27382735273217375a1b371537182703270a187b1a5b394a1738073758143717031))).map Grid.toRows)
private def box27688_10_gram45_run0 : Option (Grid 12) := box27688_10_gram45_run0Rows.map Grid.ofRows
private theorem box27688_10_gram45_run0_eq : (box27688_10_gram43_right.bind (run row27688Orientation.signs 21 0xa152a28752b6b573b27382735273217375a1b371537182703270a187b1a5b394a1738073758143717031)) = box27688_10_gram45_run0 := by decide +kernel

private theorem box27688_10_gram45_run : box27688_10_gram43_right.bind (run row27688Orientation.signs 21 0xa152a28752b6b573b27382735273217375a1b371537182703270a187b1a5b394a1738073758143717031) = box27688_10_gram45_run0 :=
  box27688_10_gram45_run0_eq

def box27688_10_gram45 : Tree 12 := .close 21 0xa152a28752b6b573b27382735273217375a1b371537182703270a187b1a5b394a1738073758143717031
private theorem box27688_10_gram45_checked : box27688_10_gram45.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram45_run (by decide +kernel)

def box27688_10_gram43 : Tree 12 := .split 50 0xb1a5b394b173b073b571b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b394b173b073b571b371b490b394b173b073b371b490b1a5b394b073b571b371b490b173b073b371b1a5b173a173b3714031a387b1a5b57343717031 1 7 (-75345417407993) box27688_10_gram44 box27688_10_gram45
private theorem box27688_10_gram43_checked : box27688_10_gram43.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram43_run box27688_10_gram43_left_eq box27688_10_gram43_right_eq box27688_10_gram44_checked box27688_10_gram45_checked

private def box27688_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram42_right.bind (run row27688Orientation.signs 32 0x52b6b574b2735273b562753254715371b490b3a952b6b375b26575a390a3b573b2735273b072b56275325371a9b052b6b375b265b573b2735273b073b072b5627532b3a952b6b26575a390a3b573b27352735371a940b3a952b6b37575a3b573b273a4715371a940b3a9b37575a3a173a073a47140313270a940a387a187a0878173807343717031))).map Grid.toRows)
private def box27688_10_gram46_run0 : Option (Grid 12) := box27688_10_gram46_run0Rows.map Grid.ofRows
private theorem box27688_10_gram46_run0_eq : (box27688_10_gram42_right.bind (run row27688Orientation.signs 32 0x52b6b574b2735273b562753254715371b490b3a952b6b375b26575a390a3b573b2735273b072b56275325371a9b052b6b375b265b573b2735273b073b072b5627532b3a952b6b26575a390a3b573b27352735371a940b3a952b6b37575a3b573b273a4715371a940b3a9b37575a3a173a073a47140313270a940a387a187a0878173807343717031)) = box27688_10_gram46_run0 := by decide +kernel

private def box27688_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram46_run0.bind (run row27688Orientation.signs 32 0x52b6b574b2735273b562753254715371b490b3a952b6b375b26575a390a3b573b2735273b072b56275325371a9b052b6b375b265b573b2735273b073b072b5627532b3a952b6b265))).map Grid.toRows)
private def box27688_10_gram46_run32 : Option (Grid 12) := box27688_10_gram46_run32Rows.map Grid.ofRows
private theorem box27688_10_gram46_run32_eq : (box27688_10_gram46_run0.bind (run row27688Orientation.signs 32 0x52b6b574b2735273b562753254715371b490b3a952b6b375b26575a390a3b573b2735273b072b56275325371a9b052b6b375b265b573b2735273b073b072b5627532b3a952b6b265)) = box27688_10_gram46_run32 := by decide +kernel

private def box27688_10_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram46_run32.bind (run row27688Orientation.signs 4 0x52b6b574b2735273))).map Grid.toRows)
private def box27688_10_gram46_run64 : Option (Grid 12) := box27688_10_gram46_run64Rows.map Grid.ofRows
private theorem box27688_10_gram46_run64_eq : (box27688_10_gram46_run32.bind (run row27688Orientation.signs 4 0x52b6b574b2735273)) = box27688_10_gram46_run64 := by decide +kernel

private theorem box27688_10_gram46_run : box27688_10_gram42_right.bind (run row27688Orientation.signs 68 0x52b6b574b2735273b562753254715371b490b3a952b6b375b26575a390a3b573b2735273b072b56275325371a9b052b6b375b265b573b2735273b073b072b5627532b3a952b6b26575a390a3b573b27352735371a940b3a952b6b37575a3b573b273a4715371a940b3a9b37575a3a173a073a47140313270a940a387a187a0878173807343717031) = box27688_10_gram46_run64 :=
  run_from_eq row27688Orientation.signs 32 36 0x52b6b574b2735273b562753254715371b490b3a952b6b375b26575a390a3b573b2735273b072b56275325371a9b052b6b375b265b573b2735273b073b072b5627532b3a952b6b26575a390a3b573b27352735371a940b3a952b6b37575a3b573b273a4715371a940b3a9b37575a3a173a073a47140313270a940a387a187a0878173807343717031 box27688_10_gram46_run0_eq (run_from_eq row27688Orientation.signs 32 4 0x52b6b574b2735273b562753254715371b490b3a952b6b375b26575a390a3b573b2735273b072b56275325371a9b052b6b375b265b573b2735273b073b072b5627532b3a952b6b265 box27688_10_gram46_run32_eq (box27688_10_gram46_run64_eq))

def box27688_10_gram46 : Tree 12 := .close 68 0x52b6b574b2735273b562753254715371b490b3a952b6b375b26575a390a3b573b2735273b072b56275325371a9b052b6b375b265b573b2735273b073b072b5627532b3a952b6b26575a390a3b573b27352735371a940b3a952b6b37575a3b573b273a4715371a940b3a9b37575a3a173a073a47140313270a940a387a187a0878173807343717031
private theorem box27688_10_gram46_checked : box27688_10_gram46.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram46_run (by decide +kernel)

def box27688_10_gram42 : Tree 12 := .split 12 0x53717581b4a875a1a4714031b0a7a187a087a17343717031 3 7 (33945616369221) box27688_10_gram43 box27688_10_gram46
private theorem box27688_10_gram42_checked : box27688_10_gram42.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram42_run box27688_10_gram42_left_eq box27688_10_gram42_right_eq box27688_10_gram43_checked box27688_10_gram46_checked

def box27688_10_gram34 : Tree 12 := .split 2 0x75a3a387 1 7 (-81005383912853) box27688_10_gram35 box27688_10_gram42
private theorem box27688_10_gram34_checked : box27688_10_gram34.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram34_run box27688_10_gram34_left_eq box27688_10_gram34_right_eq box27688_10_gram35_checked box27688_10_gram42_checked

private def box27688_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram33_right.bind (run row27688Orientation.signs 3 0xa387a0877031))).map Grid.toRows)
private def box27688_10_gram47_run0 : Option (Grid 12) := box27688_10_gram47_run0Rows.map Grid.ofRows
private theorem box27688_10_gram47_run0_eq : (box27688_10_gram33_right.bind (run row27688Orientation.signs 3 0xa387a0877031)) = box27688_10_gram47_run0 := by decide +kernel

private theorem box27688_10_gram47_run : box27688_10_gram33_right.bind (run row27688Orientation.signs 3 0xa387a0877031) = box27688_10_gram47_run0 :=
  box27688_10_gram47_run0_eq

private def box27688_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram47_run0 0 0 1 7 (-81005383912853) false).map Grid.toRows)
private def box27688_10_gram47_left : Option (Grid 12) := box27688_10_gram47_leftRows.map Grid.ofRows
private theorem box27688_10_gram47_left_eq : splitChild? row27688Orientation.signs box27688_10_gram47_run0 0 0 1 7 (-81005383912853) false = box27688_10_gram47_left := by decide +kernel

private def box27688_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram47_run0 0 0 1 7 (-81005383912853) true).map Grid.toRows)
private def box27688_10_gram47_right : Option (Grid 12) := box27688_10_gram47_rightRows.map Grid.ofRows
private theorem box27688_10_gram47_right_eq : splitChild? row27688Orientation.signs box27688_10_gram47_run0 0 0 1 7 (-81005383912853) true = box27688_10_gram47_right := by decide +kernel

private def box27688_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram47_left.bind (run row27688Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27688_10_gram48_run0 : Option (Grid 12) := box27688_10_gram48_run0Rows.map Grid.ofRows
private theorem box27688_10_gram48_run0_eq : (box27688_10_gram47_left.bind (run row27688Orientation.signs 1 0x75a3)) = box27688_10_gram48_run0 := by decide +kernel

private theorem box27688_10_gram48_run : box27688_10_gram47_left.bind (run row27688Orientation.signs 1 0x75a3) = box27688_10_gram48_run0 :=
  box27688_10_gram48_run0_eq

private def box27688_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram48_run0 0 0 3 7 (53025411379165) false).map Grid.toRows)
private def box27688_10_gram48_left : Option (Grid 12) := box27688_10_gram48_leftRows.map Grid.ofRows
private theorem box27688_10_gram48_left_eq : splitChild? row27688Orientation.signs box27688_10_gram48_run0 0 0 3 7 (53025411379165) false = box27688_10_gram48_left := by decide +kernel

private def box27688_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram48_run0 0 0 3 7 (53025411379165) true).map Grid.toRows)
private def box27688_10_gram48_right : Option (Grid 12) := box27688_10_gram48_rightRows.map Grid.ofRows
private theorem box27688_10_gram48_right_eq : splitChild? row27688Orientation.signs box27688_10_gram48_run0 0 0 3 7 (53025411379165) true = box27688_10_gram48_right := by decide +kernel

private def box27688_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram48_left.bind (run row27688Orientation.signs 22 0x312021a52185327552b675a3b573b273a27382735273a1733270b3a9a387b37575a3a973b573217353717031))).map Grid.toRows)
private def box27688_10_gram49_run0 : Option (Grid 12) := box27688_10_gram49_run0Rows.map Grid.ofRows
private theorem box27688_10_gram49_run0_eq : (box27688_10_gram48_left.bind (run row27688Orientation.signs 22 0x312021a52185327552b675a3b573b273a27382735273a1733270b3a9a387b37575a3a973b573217353717031)) = box27688_10_gram49_run0 := by decide +kernel

private theorem box27688_10_gram49_run : box27688_10_gram48_left.bind (run row27688Orientation.signs 22 0x312021a52185327552b675a3b573b273a27382735273a1733270b3a9a387b37575a3a973b573217353717031) = box27688_10_gram49_run0 :=
  box27688_10_gram49_run0_eq

def box27688_10_gram49 : Tree 12 := .close 22 0x312021a52185327552b675a3b573b273a27382735273a1733270b3a9a387b37575a3a973b573217353717031
private theorem box27688_10_gram49_checked : box27688_10_gram49.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram49_run (by decide +kernel)

private def box27688_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram48_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a7a387b3757031))).map Grid.toRows)
private def box27688_10_gram50_run0 : Option (Grid 12) := box27688_10_gram50_run0Rows.map Grid.ofRows
private theorem box27688_10_gram50_run0_eq : (box27688_10_gram48_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a7a387b3757031)) = box27688_10_gram50_run0 := by decide +kernel

private theorem box27688_10_gram50_run : box27688_10_gram48_right.bind (run row27688Orientation.signs 10 0x52b652a3b573b273a2733270b3a7a387b3757031) = box27688_10_gram50_run0 :=
  box27688_10_gram50_run0_eq

def box27688_10_gram50 : Tree 12 := .close 10 0x52b652a3b573b273a2733270b3a7a387b3757031
private theorem box27688_10_gram50_checked : box27688_10_gram50.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram50_run (by decide +kernel)

def box27688_10_gram48 : Tree 12 := .split 1 0x75a3 3 7 (53025411379165) box27688_10_gram49 box27688_10_gram50
private theorem box27688_10_gram48_checked : box27688_10_gram48.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram47_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram48_run box27688_10_gram48_left_eq box27688_10_gram48_right_eq box27688_10_gram49_checked box27688_10_gram50_checked

private def box27688_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram47_right.bind (run row27688Orientation.signs 9 0xa94075a3a4714031a1878173a07343717031))).map Grid.toRows)
private def box27688_10_gram51_run0 : Option (Grid 12) := box27688_10_gram51_run0Rows.map Grid.ofRows
private theorem box27688_10_gram51_run0_eq : (box27688_10_gram47_right.bind (run row27688Orientation.signs 9 0xa94075a3a4714031a1878173a07343717031)) = box27688_10_gram51_run0 := by decide +kernel

private theorem box27688_10_gram51_run : box27688_10_gram47_right.bind (run row27688Orientation.signs 9 0xa94075a3a4714031a1878173a07343717031) = box27688_10_gram51_run0 :=
  box27688_10_gram51_run0_eq

private def box27688_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram51_run0 0 0 3 7 (53025411379165) false).map Grid.toRows)
private def box27688_10_gram51_left : Option (Grid 12) := box27688_10_gram51_leftRows.map Grid.ofRows
private theorem box27688_10_gram51_left_eq : splitChild? row27688Orientation.signs box27688_10_gram51_run0 0 0 3 7 (53025411379165) false = box27688_10_gram51_left := by decide +kernel

private def box27688_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram51_run0 0 0 3 7 (53025411379165) true).map Grid.toRows)
private def box27688_10_gram51_right : Option (Grid 12) := box27688_10_gram51_rightRows.map Grid.ofRows
private theorem box27688_10_gram51_right_eq : splitChild? row27688Orientation.signs box27688_10_gram51_run0 0 0 3 7 (53025411379165) true = box27688_10_gram51_right := by decide +kernel

private def box27688_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram51_left.bind (run row27688Orientation.signs 14 0x753252b675a3b573b273527353713270b3a9a387b37575a353717031))).map Grid.toRows)
private def box27688_10_gram52_run0 : Option (Grid 12) := box27688_10_gram52_run0Rows.map Grid.ofRows
private theorem box27688_10_gram52_run0_eq : (box27688_10_gram51_left.bind (run row27688Orientation.signs 14 0x753252b675a3b573b273527353713270b3a9a387b37575a353717031)) = box27688_10_gram52_run0 := by decide +kernel

private theorem box27688_10_gram52_run : box27688_10_gram51_left.bind (run row27688Orientation.signs 14 0x753252b675a3b573b273527353713270b3a9a387b37575a353717031) = box27688_10_gram52_run0 :=
  box27688_10_gram52_run0_eq

def box27688_10_gram52 : Tree 12 := .close 14 0x753252b675a3b573b273527353713270b3a9a387b37575a353717031
private theorem box27688_10_gram52_checked : box27688_10_gram52.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram52_run (by decide +kernel)

private def box27688_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram51_right.bind (run row27688Orientation.signs 9 0x52b652a3b573b273a2733270b3a7a387b375))).map Grid.toRows)
private def box27688_10_gram53_run0 : Option (Grid 12) := box27688_10_gram53_run0Rows.map Grid.ofRows
private theorem box27688_10_gram53_run0_eq : (box27688_10_gram51_right.bind (run row27688Orientation.signs 9 0x52b652a3b573b273a2733270b3a7a387b375)) = box27688_10_gram53_run0 := by decide +kernel

private theorem box27688_10_gram53_run : box27688_10_gram51_right.bind (run row27688Orientation.signs 9 0x52b652a3b573b273a2733270b3a7a387b375) = box27688_10_gram53_run0 :=
  box27688_10_gram53_run0_eq

def box27688_10_gram53 : Tree 12 := .close 9 0x52b652a3b573b273a2733270b3a7a387b375
private theorem box27688_10_gram53_checked : box27688_10_gram53.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram53_run (by decide +kernel)

def box27688_10_gram51 : Tree 12 := .split 9 0xa94075a3a4714031a1878173a07343717031 3 7 (53025411379165) box27688_10_gram52 box27688_10_gram53
private theorem box27688_10_gram51_checked : box27688_10_gram51.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram47_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram51_run box27688_10_gram51_left_eq box27688_10_gram51_right_eq box27688_10_gram52_checked box27688_10_gram53_checked

def box27688_10_gram47 : Tree 12 := .split 3 0xa387a0877031 1 7 (-81005383912853) box27688_10_gram48 box27688_10_gram51
private theorem box27688_10_gram47_checked : box27688_10_gram47.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram47_run box27688_10_gram47_left_eq box27688_10_gram47_right_eq box27688_10_gram48_checked box27688_10_gram51_checked

def box27688_10_gram33 : Tree 12 := .split 1 0x7541 3 7 (43485513874193) box27688_10_gram34 box27688_10_gram47
private theorem box27688_10_gram33_checked : box27688_10_gram33.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram33_run box27688_10_gram33_left_eq box27688_10_gram33_right_eq box27688_10_gram34_checked box27688_10_gram47_checked

def box27688_10_gram19 : Tree 12 := .split 0 0x0 1 7 (-92325316922573) box27688_10_gram20 box27688_10_gram33
private theorem box27688_10_gram19_checked : box27688_10_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram19_run box27688_10_gram19_left_eq box27688_10_gram19_right_eq box27688_10_gram20_checked box27688_10_gram33_checked

private def box27688_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram18_right.bind (run row27688Orientation.signs 2 0xa3875084))).map Grid.toRows)
private def box27688_10_gram54_run0 : Option (Grid 12) := box27688_10_gram54_run0Rows.map Grid.ofRows
private theorem box27688_10_gram54_run0_eq : (box27688_10_gram18_right.bind (run row27688Orientation.signs 2 0xa3875084)) = box27688_10_gram54_run0 := by decide +kernel

private theorem box27688_10_gram54_run : box27688_10_gram18_right.bind (run row27688Orientation.signs 2 0xa3875084) = box27688_10_gram54_run0 :=
  box27688_10_gram54_run0_eq

private def box27688_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram54_run0 0 0 1 7 (-92325316922573) false).map Grid.toRows)
private def box27688_10_gram54_left : Option (Grid 12) := box27688_10_gram54_leftRows.map Grid.ofRows
private theorem box27688_10_gram54_left_eq : splitChild? row27688Orientation.signs box27688_10_gram54_run0 0 0 1 7 (-92325316922573) false = box27688_10_gram54_left := by decide +kernel

private def box27688_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_10_gram54_run0 0 0 1 7 (-92325316922573) true).map Grid.toRows)
private def box27688_10_gram54_right : Option (Grid 12) := box27688_10_gram54_rightRows.map Grid.ofRows
private theorem box27688_10_gram54_right_eq : splitChild? row27688Orientation.signs box27688_10_gram54_run0 0 0 1 7 (-92325316922573) true = box27688_10_gram54_right := by decide +kernel

private def box27688_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram54_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531))).map Grid.toRows)
private def box27688_10_gram55_run0 : Option (Grid 12) := box27688_10_gram55_run0Rows.map Grid.ofRows
private theorem box27688_10_gram55_run0_eq : (box27688_10_gram54_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531)) = box27688_10_gram55_run0 := by decide +kernel

private theorem box27688_10_gram55_run : box27688_10_gram54_left.bind (run row27688Orientation.signs 9 0x73a575a375212130321052a3217332717531) = box27688_10_gram55_run0 :=
  box27688_10_gram55_run0_eq

def box27688_10_gram55 : Tree 12 := .close 9 0x73a575a375212130321052a3217332717531
private theorem box27688_10_gram55_checked : box27688_10_gram55.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box27688_10_gram55_run (by decide +kernel)

private def box27688_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_10_gram54_right.bind (run row27688Orientation.signs 23 0x52b6b265b5a3b27352733270b3a57385705170315031b3a7a387538773857583b573857353877385b37575a37541))).map Grid.toRows)
private def box27688_10_gram56_run0 : Option (Grid 12) := box27688_10_gram56_run0Rows.map Grid.ofRows
private theorem box27688_10_gram56_run0_eq : (box27688_10_gram54_right.bind (run row27688Orientation.signs 23 0x52b6b265b5a3b27352733270b3a57385705170315031b3a7a387538773857583b573857353877385b37575a37541)) = box27688_10_gram56_run0 := by decide +kernel

private theorem box27688_10_gram56_run : box27688_10_gram54_right.bind (run row27688Orientation.signs 23 0x52b6b265b5a3b27352733270b3a57385705170315031b3a7a387538773857583b573857353877385b37575a37541) = box27688_10_gram56_run0 :=
  box27688_10_gram56_run0_eq

def box27688_10_gram56 : Tree 12 := .close 23 0x52b6b265b5a3b27352733270b3a57385705170315031b3a7a387538773857583b573857353877385b37575a37541
private theorem box27688_10_gram56_checked : box27688_10_gram56.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box27688_10_gram56_run (by decide +kernel)

def box27688_10_gram54 : Tree 12 := .split 2 0xa3875084 1 7 (-92325316922573) box27688_10_gram55 box27688_10_gram56
private theorem box27688_10_gram54_checked : box27688_10_gram54.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box27688_10_gram54_run box27688_10_gram54_left_eq box27688_10_gram54_right_eq box27688_10_gram55_checked box27688_10_gram56_checked

def box27688_10_gram18 : Tree 12 := .split 0 0x0 3 7 (62565308884137) box27688_10_gram19 box27688_10_gram54
theorem box27688_10_gram18_checked : box27688_10_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box27688_10_gram18_run box27688_10_gram18_left_eq box27688_10_gram18_right_eq box27688_10_gram19_checked box27688_10_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
