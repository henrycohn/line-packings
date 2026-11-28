module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram2094_run : box27686_30_gram2093_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram2093_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram2093_left

private def box27686_30_gram2094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2093_left 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2094_left : Option (Grid 12) := box27686_30_gram2094_leftRows.map Grid.ofRows
private theorem box27686_30_gram2094_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2093_left 0 0 1 7 (-40828986136859) false = box27686_30_gram2094_left := by decide +kernel

private def box27686_30_gram2094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2093_left 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2094_right : Option (Grid 12) := box27686_30_gram2094_rightRows.map Grid.ofRows
private theorem box27686_30_gram2094_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2093_left 0 0 1 7 (-40828986136859) true = box27686_30_gram2094_right := by decide +kernel

private def box27686_30_gram2095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2094_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_30_gram2095_run0 : Option (Grid 12) := box27686_30_gram2095_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2095_run0_eq : (box27686_30_gram2094_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_30_gram2095_run0 := by decide +kernel

private theorem box27686_30_gram2095_run : box27686_30_gram2094_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_30_gram2095_run0 :=
  box27686_30_gram2095_run0_eq

private def box27686_30_gram2095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2095_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram2095_left : Option (Grid 12) := box27686_30_gram2095_leftRows.map Grid.ofRows
private theorem box27686_30_gram2095_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2095_run0 0 0 3 7 (98063949202180) false = box27686_30_gram2095_left := by decide +kernel

private def box27686_30_gram2095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2095_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram2095_right : Option (Grid 12) := box27686_30_gram2095_rightRows.map Grid.ofRows
private theorem box27686_30_gram2095_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2095_run0 0 0 3 7 (98063949202180) true = box27686_30_gram2095_right := by decide +kernel

private def box27686_30_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2095_left.bind (run row27686Orientation.signs 7 0x6372765363722173327053717031))).map Grid.toRows)
private def box27686_30_gram2096_run0 : Option (Grid 12) := box27686_30_gram2096_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2096_run0_eq : (box27686_30_gram2095_left.bind (run row27686Orientation.signs 7 0x6372765363722173327053717031)) = box27686_30_gram2096_run0 := by decide +kernel

private theorem box27686_30_gram2096_run : box27686_30_gram2095_left.bind (run row27686Orientation.signs 7 0x6372765363722173327053717031) = box27686_30_gram2096_run0 :=
  box27686_30_gram2096_run0_eq

private def box27686_30_gram2096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2096_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram2096_left : Option (Grid 12) := box27686_30_gram2096_leftRows.map Grid.ofRows
private theorem box27686_30_gram2096_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2096_run0 0 0 1 10 (102854215098939) false = box27686_30_gram2096_left := by decide +kernel

private def box27686_30_gram2096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2096_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram2096_right : Option (Grid 12) := box27686_30_gram2096_rightRows.map Grid.ofRows
private theorem box27686_30_gram2096_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2096_run0 0 0 1 10 (102854215098939) true = box27686_30_gram2096_right := by decide +kernel

private def box27686_30_gram2097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2096_left.bind (run row27686Orientation.signs 19 0x7653637298407653637284a05273807376535371403143a787a3a273a07375a184a1a471a371))).map Grid.toRows)
private def box27686_30_gram2097_run0 : Option (Grid 12) := box27686_30_gram2097_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2097_run0_eq : (box27686_30_gram2096_left.bind (run row27686Orientation.signs 19 0x7653637298407653637284a05273807376535371403143a787a3a273a07375a184a1a471a371)) = box27686_30_gram2097_run0 := by decide +kernel

private theorem box27686_30_gram2097_run : box27686_30_gram2096_left.bind (run row27686Orientation.signs 19 0x7653637298407653637284a05273807376535371403143a787a3a273a07375a184a1a471a371) = box27686_30_gram2097_run0 :=
  box27686_30_gram2097_run0_eq

private def box27686_30_gram2097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2097_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2097_left : Option (Grid 12) := box27686_30_gram2097_leftRows.map Grid.ofRows
private theorem box27686_30_gram2097_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2097_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2097_left := by decide +kernel

private def box27686_30_gram2097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2097_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2097_right : Option (Grid 12) := box27686_30_gram2097_rightRows.map Grid.ofRows
private theorem box27686_30_gram2097_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2097_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2097_right := by decide +kernel

private def box27686_30_gram2098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2097_left.bind (run row27686Orientation.signs 30 0x98b696758675978385739753984387a185a1857153719541762184a021a0617581936173a07391436352763275a154a1a471a3716371437132717031))).map Grid.toRows)
private def box27686_30_gram2098_run0 : Option (Grid 12) := box27686_30_gram2098_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2098_run0_eq : (box27686_30_gram2097_left.bind (run row27686Orientation.signs 30 0x98b696758675978385739753984387a185a1857153719541762184a021a0617581936173a07391436352763275a154a1a471a3716371437132717031)) = box27686_30_gram2098_run0 := by decide +kernel

private theorem box27686_30_gram2098_run : box27686_30_gram2097_left.bind (run row27686Orientation.signs 30 0x98b696758675978385739753984387a185a1857153719541762184a021a0617581936173a07391436352763275a154a1a471a3716371437132717031) = box27686_30_gram2098_run0 :=
  box27686_30_gram2098_run0_eq

def box27686_30_gram2098 : Tree 12 := .close 30 0x98b696758675978385739753984387a185a1857153719541762184a021a0617581936173a07391436352763275a154a1a471a3716371437132717031
private theorem box27686_30_gram2098_checked : box27686_30_gram2098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2097_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2098_run (by decide +kernel)

private def box27686_30_gram2099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2097_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b89675867561758193978397539843954185418621762184a082a021a0a94043a761a5a67587a38493a9838573a0738073a6539143a0726072635275a154a1a471a37153714371a2717031))).map Grid.toRows)
private def box27686_30_gram2099_run0 : Option (Grid 12) := box27686_30_gram2099_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2099_run0_eq : (box27686_30_gram2097_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b89675867561758193978397539843954185418621762184a082a021a0a94043a761a5a67587a38493a9838573a0738073a6539143a0726072635275a154a1a471a37153714371a2717031)) = box27686_30_gram2099_run0 := by decide +kernel

private def box27686_30_gram2099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2099_run0.bind (run row27686Orientation.signs 11 0x76217680618086b960a996b896758675617581939783))).map Grid.toRows)
private def box27686_30_gram2099_run32 : Option (Grid 12) := box27686_30_gram2099_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2099_run32_eq : (box27686_30_gram2099_run0.bind (run row27686Orientation.signs 11 0x76217680618086b960a996b896758675617581939783)) = box27686_30_gram2099_run32 := by decide +kernel

private theorem box27686_30_gram2099_run : box27686_30_gram2097_right.bind (run row27686Orientation.signs 43 0x76217680618086b960a996b89675867561758193978397539843954185418621762184a082a021a0a94043a761a5a67587a38493a9838573a0738073a6539143a0726072635275a154a1a471a37153714371a2717031) = box27686_30_gram2099_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x76217680618086b960a996b89675867561758193978397539843954185418621762184a082a021a0a94043a761a5a67587a38493a9838573a0738073a6539143a0726072635275a154a1a471a37153714371a2717031 box27686_30_gram2099_run0_eq (box27686_30_gram2099_run32_eq)

def box27686_30_gram2099 : Tree 12 := .close 43 0x76217680618086b960a996b89675867561758193978397539843954185418621762184a082a021a0a94043a761a5a67587a38493a9838573a0738073a6539143a0726072635275a154a1a471a37153714371a2717031
private theorem box27686_30_gram2099_checked : box27686_30_gram2099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2097_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2099_run (by decide +kernel)

def box27686_30_gram2097 : Tree 12 := .split 19 0x7653637298407653637284a05273807376535371403143a787a3a273a07375a184a1a471a371 1 7 (-46305293228487) box27686_30_gram2098 box27686_30_gram2099
private theorem box27686_30_gram2097_checked : box27686_30_gram2097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2096_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2097_run box27686_30_gram2097_left_eq box27686_30_gram2097_right_eq box27686_30_gram2098_checked box27686_30_gram2099_checked

private def box27686_30_gram2100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2096_right.bind (run row27686Orientation.signs 25 0x76536352637298407653637284a08493527380737653637261525371403132a043a787a3a2735273a073765375a1a471a371))).map Grid.toRows)
private def box27686_30_gram2100_run0 : Option (Grid 12) := box27686_30_gram2100_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2100_run0_eq : (box27686_30_gram2096_right.bind (run row27686Orientation.signs 25 0x76536352637298407653637284a08493527380737653637261525371403132a043a787a3a2735273a073765375a1a471a371)) = box27686_30_gram2100_run0 := by decide +kernel

private theorem box27686_30_gram2100_run : box27686_30_gram2096_right.bind (run row27686Orientation.signs 25 0x76536352637298407653637284a08493527380737653637261525371403132a043a787a3a2735273a073765375a1a471a371) = box27686_30_gram2100_run0 :=
  box27686_30_gram2100_run0_eq

private def box27686_30_gram2100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2100_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2100_left : Option (Grid 12) := box27686_30_gram2100_leftRows.map Grid.ofRows
private theorem box27686_30_gram2100_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2100_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2100_left := by decide +kernel

private def box27686_30_gram2100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2100_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2100_right : Option (Grid 12) := box27686_30_gram2100_rightRows.map Grid.ofRows
private theorem box27686_30_gram2100_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2100_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2100_right := by decide +kernel

private def box27686_30_gram2101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2100_left.bind (run row27686Orientation.signs 28 0x98b696758675978385739753984387a1857153719541762184a021a0617587a38193a07380739143763275a1a4715471a371637143717031))).map Grid.toRows)
private def box27686_30_gram2101_run0 : Option (Grid 12) := box27686_30_gram2101_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2101_run0_eq : (box27686_30_gram2100_left.bind (run row27686Orientation.signs 28 0x98b696758675978385739753984387a1857153719541762184a021a0617587a38193a07380739143763275a1a4715471a371637143717031)) = box27686_30_gram2101_run0 := by decide +kernel

private theorem box27686_30_gram2101_run : box27686_30_gram2100_left.bind (run row27686Orientation.signs 28 0x98b696758675978385739753984387a1857153719541762184a021a0617587a38193a07380739143763275a1a4715471a371637143717031) = box27686_30_gram2101_run0 :=
  box27686_30_gram2101_run0_eq

def box27686_30_gram2101 : Tree 12 := .close 28 0x98b696758675978385739753984387a1857153719541762184a021a0617587a38193a07380739143763275a1a4715471a371637143717031
private theorem box27686_30_gram2101_checked : box27686_30_gram2101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2100_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2101_run (by decide +kernel)

private def box27686_30_gram2102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2100_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838673857397539843637153719541762184a021a061a587a3a0738073a6539143a072635275a154a1a4715471a37153714371a2717031))).map Grid.toRows)
private def box27686_30_gram2102_run0 : Option (Grid 12) := box27686_30_gram2102_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2102_run0_eq : (box27686_30_gram2100_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838673857397539843637153719541762184a021a061a587a3a0738073a6539143a072635275a154a1a4715471a37153714371a2717031)) = box27686_30_gram2102_run0 := by decide +kernel

private def box27686_30_gram2102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2102_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_30_gram2102_run32 : Option (Grid 12) := box27686_30_gram2102_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2102_run32_eq : (box27686_30_gram2102_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_30_gram2102_run32 := by decide +kernel

private theorem box27686_30_gram2102_run : box27686_30_gram2100_right.bind (run row27686Orientation.signs 33 0x86b996b898b69675867597838673857397539843637153719541762184a021a061a587a3a0738073a6539143a072635275a154a1a4715471a37153714371a2717031) = box27686_30_gram2102_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b69675867597838673857397539843637153719541762184a021a061a587a3a0738073a6539143a072635275a154a1a4715471a37153714371a2717031 box27686_30_gram2102_run0_eq (box27686_30_gram2102_run32_eq)

def box27686_30_gram2102 : Tree 12 := .close 33 0x86b996b898b69675867597838673857397539843637153719541762184a021a061a587a3a0738073a6539143a072635275a154a1a4715471a37153714371a2717031
private theorem box27686_30_gram2102_checked : box27686_30_gram2102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2100_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2102_run (by decide +kernel)

def box27686_30_gram2100 : Tree 12 := .split 25 0x76536352637298407653637284a08493527380737653637261525371403132a043a787a3a2735273a073765375a1a471a371 1 7 (-46305293228487) box27686_30_gram2101 box27686_30_gram2102
private theorem box27686_30_gram2100_checked : box27686_30_gram2100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2096_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2100_run box27686_30_gram2100_left_eq box27686_30_gram2100_right_eq box27686_30_gram2101_checked box27686_30_gram2102_checked

def box27686_30_gram2096 : Tree 12 := .split 7 0x6372765363722173327053717031 1 10 (102854215098939) box27686_30_gram2097 box27686_30_gram2100
private theorem box27686_30_gram2096_checked : box27686_30_gram2096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2095_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2096_run box27686_30_gram2096_left_eq box27686_30_gram2096_right_eq box27686_30_gram2097_checked box27686_30_gram2100_checked

private def box27686_30_gram2103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2095_right.bind (run row27686Orientation.signs 7 0x21733270a2735073a072a3717031))).map Grid.toRows)
private def box27686_30_gram2103_run0 : Option (Grid 12) := box27686_30_gram2103_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2103_run0_eq : (box27686_30_gram2095_right.bind (run row27686Orientation.signs 7 0x21733270a2735073a072a3717031)) = box27686_30_gram2103_run0 := by decide +kernel

private theorem box27686_30_gram2103_run : box27686_30_gram2095_right.bind (run row27686Orientation.signs 7 0x21733270a2735073a072a3717031) = box27686_30_gram2103_run0 :=
  box27686_30_gram2103_run0_eq

private def box27686_30_gram2103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2103_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram2103_left : Option (Grid 12) := box27686_30_gram2103_leftRows.map Grid.ofRows
private theorem box27686_30_gram2103_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2103_run0 0 0 1 10 (102854215098939) false = box27686_30_gram2103_left := by decide +kernel

private def box27686_30_gram2103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2103_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram2103_right : Option (Grid 12) := box27686_30_gram2103_rightRows.map Grid.ofRows
private theorem box27686_30_gram2103_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2103_run0 0 0 1 10 (102854215098939) true = box27686_30_gram2103_right := by decide +kernel

private def box27686_30_gram2104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2103_left.bind (run row27686Orientation.signs 21 0x7653637221a0984076536372503184a08493527376535371a271403143a7a0738073637287a175a1a471))).map Grid.toRows)
private def box27686_30_gram2104_run0 : Option (Grid 12) := box27686_30_gram2104_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2104_run0_eq : (box27686_30_gram2103_left.bind (run row27686Orientation.signs 21 0x7653637221a0984076536372503184a08493527376535371a271403143a7a0738073637287a175a1a471)) = box27686_30_gram2104_run0 := by decide +kernel

private theorem box27686_30_gram2104_run : box27686_30_gram2103_left.bind (run row27686Orientation.signs 21 0x7653637221a0984076536372503184a08493527376535371a271403143a7a0738073637287a175a1a471) = box27686_30_gram2104_run0 :=
  box27686_30_gram2104_run0_eq

private def box27686_30_gram2104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2104_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2104_left : Option (Grid 12) := box27686_30_gram2104_leftRows.map Grid.ofRows
private theorem box27686_30_gram2104_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2104_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2104_left := by decide +kernel

private def box27686_30_gram2104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2104_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2104_right : Option (Grid 12) := box27686_30_gram2104_rightRows.map Grid.ofRows
private theorem box27686_30_gram2104_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2104_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2104_right := by decide +kernel

private def box27686_30_gram2105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2104_left.bind (run row27686Orientation.signs 32 0x98b696758675978385739753984387a185a1857153719541762184a021a061a5a675617581938173a073807391436152763287a175a1a4715471a37163714371a271527132717031))).map Grid.toRows)
private def box27686_30_gram2105_run0 : Option (Grid 12) := box27686_30_gram2105_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2105_run0_eq : (box27686_30_gram2104_left.bind (run row27686Orientation.signs 32 0x98b696758675978385739753984387a185a1857153719541762184a021a061a5a675617581938173a073807391436152763287a175a1a4715471a37163714371a271527132717031)) = box27686_30_gram2105_run0 := by decide +kernel

private def box27686_30_gram2105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2105_run0.bind (run row27686Orientation.signs 4 0x98b6967586759783))).map Grid.toRows)
private def box27686_30_gram2105_run32 : Option (Grid 12) := box27686_30_gram2105_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2105_run32_eq : (box27686_30_gram2105_run0.bind (run row27686Orientation.signs 4 0x98b6967586759783)) = box27686_30_gram2105_run32 := by decide +kernel

private theorem box27686_30_gram2105_run : box27686_30_gram2104_left.bind (run row27686Orientation.signs 36 0x98b696758675978385739753984387a185a1857153719541762184a021a061a5a675617581938173a073807391436152763287a175a1a4715471a37163714371a271527132717031) = box27686_30_gram2105_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b696758675978385739753984387a185a1857153719541762184a021a061a5a675617581938173a073807391436152763287a175a1a4715471a37163714371a271527132717031 box27686_30_gram2105_run0_eq (box27686_30_gram2105_run32_eq)

def box27686_30_gram2105 : Tree 12 := .close 36 0x98b696758675978385739753984387a185a1857153719541762184a021a061a5a675617581938173a073807391436152763287a175a1a4715471a37163714371a271527132717031
private theorem box27686_30_gram2105_checked : box27686_30_gram2105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2104_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2105_run (by decide +kernel)

private def box27686_30_gram2106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2104_right.bind (run row27686Orientation.signs 32 0x826121a086b996b8967561758193978386738273984391436352763252a163715371a271954184a032a021a06370327043a761a5a675607587a35273a07380739143a072607275a154a1a4715471a37153714371a2717031))).map Grid.toRows)
private def box27686_30_gram2106_run0 : Option (Grid 12) := box27686_30_gram2106_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2106_run0_eq : (box27686_30_gram2104_right.bind (run row27686Orientation.signs 32 0x826121a086b996b8967561758193978386738273984391436352763252a163715371a271954184a032a021a06370327043a761a5a675607587a35273a07380739143a072607275a154a1a4715471a37153714371a2717031)) = box27686_30_gram2106_run0 := by decide +kernel

private def box27686_30_gram2106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2106_run0.bind (run row27686Orientation.signs 12 0x826121a086b996b896756175819397838673827398439143))).map Grid.toRows)
private def box27686_30_gram2106_run32 : Option (Grid 12) := box27686_30_gram2106_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2106_run32_eq : (box27686_30_gram2106_run0.bind (run row27686Orientation.signs 12 0x826121a086b996b896756175819397838673827398439143)) = box27686_30_gram2106_run32 := by decide +kernel

private theorem box27686_30_gram2106_run : box27686_30_gram2104_right.bind (run row27686Orientation.signs 44 0x826121a086b996b8967561758193978386738273984391436352763252a163715371a271954184a032a021a06370327043a761a5a675607587a35273a07380739143a072607275a154a1a4715471a37153714371a2717031) = box27686_30_gram2106_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826121a086b996b8967561758193978386738273984391436352763252a163715371a271954184a032a021a06370327043a761a5a675607587a35273a07380739143a072607275a154a1a4715471a37153714371a2717031 box27686_30_gram2106_run0_eq (box27686_30_gram2106_run32_eq)

def box27686_30_gram2106 : Tree 12 := .close 44 0x826121a086b996b8967561758193978386738273984391436352763252a163715371a271954184a032a021a06370327043a761a5a675607587a35273a07380739143a072607275a154a1a4715471a37153714371a2717031
private theorem box27686_30_gram2106_checked : box27686_30_gram2106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2104_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2106_run (by decide +kernel)

def box27686_30_gram2104 : Tree 12 := .split 21 0x7653637221a0984076536372503184a08493527376535371a271403143a7a0738073637287a175a1a471 1 7 (-46305293228487) box27686_30_gram2105 box27686_30_gram2106
private theorem box27686_30_gram2104_checked : box27686_30_gram2104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2103_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2104_run box27686_30_gram2104_left_eq box27686_30_gram2104_right_eq box27686_30_gram2105_checked box27686_30_gram2106_checked

private def box27686_30_gram2107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2103_right.bind (run row27686Orientation.signs 27 0x63727653637252a121a0984076536372a271503184a021a084938073765363725371a271403121a043a787a3a07375a1a471a371a271))).map Grid.toRows)
private def box27686_30_gram2107_run0 : Option (Grid 12) := box27686_30_gram2107_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2107_run0_eq : (box27686_30_gram2103_right.bind (run row27686Orientation.signs 27 0x63727653637252a121a0984076536372a271503184a021a084938073765363725371a271403121a043a787a3a07375a1a471a371a271)) = box27686_30_gram2107_run0 := by decide +kernel

private theorem box27686_30_gram2107_run : box27686_30_gram2103_right.bind (run row27686Orientation.signs 27 0x63727653637252a121a0984076536372a271503184a021a084938073765363725371a271403121a043a787a3a07375a1a471a371a271) = box27686_30_gram2107_run0 :=
  box27686_30_gram2107_run0_eq

private def box27686_30_gram2107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2107_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2107_left : Option (Grid 12) := box27686_30_gram2107_leftRows.map Grid.ofRows
private theorem box27686_30_gram2107_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2107_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2107_left := by decide +kernel

private def box27686_30_gram2107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2107_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2107_right : Option (Grid 12) := box27686_30_gram2107_rightRows.map Grid.ofRows
private theorem box27686_30_gram2107_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2107_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2107_right := by decide +kernel

private def box27686_30_gram2108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2107_left.bind (run row27686Orientation.signs 32 0x76217680618086b996b8967586756175978386738573817380736073975398439541762184a021a043a761a587a3a0738073a6539143a0726072635275a1a4715471a371637153714371527132717031))).map Grid.toRows)
private def box27686_30_gram2108_run0 : Option (Grid 12) := box27686_30_gram2108_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2108_run0_eq : (box27686_30_gram2107_left.bind (run row27686Orientation.signs 32 0x76217680618086b996b8967586756175978386738573817380736073975398439541762184a021a043a761a587a3a0738073a6539143a0726072635275a1a4715471a371637153714371527132717031)) = box27686_30_gram2108_run0 := by decide +kernel

private def box27686_30_gram2108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2108_run0.bind (run row27686Orientation.signs 8 0x76217680618086b996b8967586756175))).map Grid.toRows)
private def box27686_30_gram2108_run32 : Option (Grid 12) := box27686_30_gram2108_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2108_run32_eq : (box27686_30_gram2108_run0.bind (run row27686Orientation.signs 8 0x76217680618086b996b8967586756175)) = box27686_30_gram2108_run32 := by decide +kernel

private theorem box27686_30_gram2108_run : box27686_30_gram2107_left.bind (run row27686Orientation.signs 40 0x76217680618086b996b8967586756175978386738573817380736073975398439541762184a021a043a761a587a3a0738073a6539143a0726072635275a1a4715471a371637153714371527132717031) = box27686_30_gram2108_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x76217680618086b996b8967586756175978386738573817380736073975398439541762184a021a043a761a587a3a0738073a6539143a0726072635275a1a4715471a371637153714371527132717031 box27686_30_gram2108_run0_eq (box27686_30_gram2108_run32_eq)

def box27686_30_gram2108 : Tree 12 := .close 40 0x76217680618086b996b8967586756175978386738573817380736073975398439541762184a021a043a761a587a3a0738073a6539143a0726072635275a1a4715471a371637153714371527132717031
private theorem box27686_30_gram2108_checked : box27686_30_gram2108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2107_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2108_run (by decide +kernel)

private def box27686_30_gram2109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2107_right.bind (run row27686Orientation.signs 32 0x826186b996b89675867561758193978386738573827397539843763263715371954184a021a06370327043a732a761a5a675607587a3a073807376539143a072607275a154a1a4715471a3714371a2717031))).map Grid.toRows)
private def box27686_30_gram2109_run0 : Option (Grid 12) := box27686_30_gram2109_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2109_run0_eq : (box27686_30_gram2107_right.bind (run row27686Orientation.signs 32 0x826186b996b89675867561758193978386738573827397539843763263715371954184a021a06370327043a732a761a5a675607587a3a073807376539143a072607275a154a1a4715471a3714371a2717031)) = box27686_30_gram2109_run0 := by decide +kernel

private def box27686_30_gram2109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2109_run0.bind (run row27686Orientation.signs 9 0x826186b996b8967586756175819397838673))).map Grid.toRows)
private def box27686_30_gram2109_run32 : Option (Grid 12) := box27686_30_gram2109_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2109_run32_eq : (box27686_30_gram2109_run0.bind (run row27686Orientation.signs 9 0x826186b996b8967586756175819397838673)) = box27686_30_gram2109_run32 := by decide +kernel

private theorem box27686_30_gram2109_run : box27686_30_gram2107_right.bind (run row27686Orientation.signs 41 0x826186b996b89675867561758193978386738573827397539843763263715371954184a021a06370327043a732a761a5a675607587a3a073807376539143a072607275a154a1a4715471a3714371a2717031) = box27686_30_gram2109_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826186b996b89675867561758193978386738573827397539843763263715371954184a021a06370327043a732a761a5a675607587a3a073807376539143a072607275a154a1a4715471a3714371a2717031 box27686_30_gram2109_run0_eq (box27686_30_gram2109_run32_eq)

def box27686_30_gram2109 : Tree 12 := .close 41 0x826186b996b89675867561758193978386738573827397539843763263715371954184a021a06370327043a732a761a5a675607587a3a073807376539143a072607275a154a1a4715471a3714371a2717031
private theorem box27686_30_gram2109_checked : box27686_30_gram2109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2107_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2109_run (by decide +kernel)

def box27686_30_gram2107 : Tree 12 := .split 27 0x63727653637252a121a0984076536372a271503184a021a084938073765363725371a271403121a043a787a3a07375a1a471a371a271 1 7 (-46305293228487) box27686_30_gram2108 box27686_30_gram2109
private theorem box27686_30_gram2107_checked : box27686_30_gram2107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2103_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2107_run box27686_30_gram2107_left_eq box27686_30_gram2107_right_eq box27686_30_gram2108_checked box27686_30_gram2109_checked

def box27686_30_gram2103 : Tree 12 := .split 7 0x21733270a2735073a072a3717031 1 10 (102854215098939) box27686_30_gram2104 box27686_30_gram2107
private theorem box27686_30_gram2103_checked : box27686_30_gram2103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2095_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2103_run box27686_30_gram2103_left_eq box27686_30_gram2103_right_eq box27686_30_gram2104_checked box27686_30_gram2107_checked

def box27686_30_gram2095 : Tree 12 := .split 1 0x75a1 3 7 (98063949202180) box27686_30_gram2096 box27686_30_gram2103
private theorem box27686_30_gram2095_checked : box27686_30_gram2095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2094_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2095_run box27686_30_gram2095_left_eq box27686_30_gram2095_right_eq box27686_30_gram2096_checked box27686_30_gram2103_checked

private def box27686_30_gram2110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2094_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_30_gram2110_run0 : Option (Grid 12) := box27686_30_gram2110_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2110_run0_eq : (box27686_30_gram2094_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_30_gram2110_run0 := by decide +kernel

private theorem box27686_30_gram2110_run : box27686_30_gram2094_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_30_gram2110_run0 :=
  box27686_30_gram2110_run0_eq

private def box27686_30_gram2110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2110_run0 0 0 3 7 (98063949202180) false).map Grid.toRows)
private def box27686_30_gram2110_left : Option (Grid 12) := box27686_30_gram2110_leftRows.map Grid.ofRows
private theorem box27686_30_gram2110_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2110_run0 0 0 3 7 (98063949202180) false = box27686_30_gram2110_left := by decide +kernel

private def box27686_30_gram2110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2110_run0 0 0 3 7 (98063949202180) true).map Grid.toRows)
private def box27686_30_gram2110_right : Option (Grid 12) := box27686_30_gram2110_rightRows.map Grid.ofRows
private theorem box27686_30_gram2110_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2110_run0 0 0 3 7 (98063949202180) true = box27686_30_gram2110_right := by decide +kernel

private def box27686_30_gram2111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2110_left.bind (run row27686Orientation.signs 9 0x637276536372217376536372327053717031))).map Grid.toRows)
private def box27686_30_gram2111_run0 : Option (Grid 12) := box27686_30_gram2111_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2111_run0_eq : (box27686_30_gram2110_left.bind (run row27686Orientation.signs 9 0x637276536372217376536372327053717031)) = box27686_30_gram2111_run0 := by decide +kernel

private theorem box27686_30_gram2111_run : box27686_30_gram2110_left.bind (run row27686Orientation.signs 9 0x637276536372217376536372327053717031) = box27686_30_gram2111_run0 :=
  box27686_30_gram2111_run0_eq

private def box27686_30_gram2111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2111_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram2111_left : Option (Grid 12) := box27686_30_gram2111_leftRows.map Grid.ofRows
private theorem box27686_30_gram2111_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2111_run0 0 0 1 10 (102854215098939) false = box27686_30_gram2111_left := by decide +kernel

private def box27686_30_gram2111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2111_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram2111_right : Option (Grid 12) := box27686_30_gram2111_rightRows.map Grid.ofRows
private theorem box27686_30_gram2111_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2111_run0 0 0 1 10 (102854215098939) true = box27686_30_gram2111_right := by decide +kernel

private def box27686_30_gram2112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2111_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186b996b898b6617596718671762196b86175867176216175762161758173975395417621983061a58073a653765391436352537143a787a3527375a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram2112_run0 : Option (Grid 12) := box27686_30_gram2112_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2112_run0_eq : (box27686_30_gram2111_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186b996b898b6617596718671762196b86175867176216175762161758173975395417621983061a58073a653765391436352537143a787a3527375a154a1a471a371)) = box27686_30_gram2112_run0 := by decide +kernel

private def box27686_30_gram2112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2112_run0.bind (run row27686Orientation.signs 5 0x86b996b898b6967186b9))).map Grid.toRows)
private def box27686_30_gram2112_run32 : Option (Grid 12) := box27686_30_gram2112_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2112_run32_eq : (box27686_30_gram2112_run0.bind (run row27686Orientation.signs 5 0x86b996b898b6967186b9)) = box27686_30_gram2112_run32 := by decide +kernel

private theorem box27686_30_gram2112_run : box27686_30_gram2111_left.bind (run row27686Orientation.signs 37 0x86b996b898b6967186b996b898b6617596718671762196b86175867176216175762161758173975395417621983061a58073a653765391436352537143a787a3527375a154a1a471a371) = box27686_30_gram2112_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b6967186b996b898b6617596718671762196b86175867176216175762161758173975395417621983061a58073a653765391436352537143a787a3527375a154a1a471a371 box27686_30_gram2112_run0_eq (box27686_30_gram2112_run32_eq)

def box27686_30_gram2112 : Tree 12 := .close 37 0x86b996b898b6967186b996b898b6617596718671762196b86175867176216175762161758173975395417621983061a58073a653765391436352537143a787a3527375a154a1a471a371
private theorem box27686_30_gram2112_checked : box27686_30_gram2112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2111_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2112_run (by decide +kernel)

private def box27686_30_gram2113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2111_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696718671762186b996b898b6617596718671762196b8617586717621617597838173975387a195417621983061a582738073a653765391436352537143a787a3527375a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram2113_run0 : Option (Grid 12) := box27686_30_gram2113_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2113_run0_eq : (box27686_30_gram2111_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696718671762186b996b898b6617596718671762196b8617586717621617597838173975387a195417621983061a582738073a653765391436352537143a787a3527375a154a1a471a371)) = box27686_30_gram2113_run0 := by decide +kernel

private def box27686_30_gram2113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2113_run0.bind (run row27686Orientation.signs 9 0x826186b996b898b696718671762186b996b8))).map Grid.toRows)
private def box27686_30_gram2113_run32 : Option (Grid 12) := box27686_30_gram2113_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2113_run32_eq : (box27686_30_gram2113_run0.bind (run row27686Orientation.signs 9 0x826186b996b898b696718671762186b996b8)) = box27686_30_gram2113_run32 := by decide +kernel

private theorem box27686_30_gram2113_run : box27686_30_gram2111_right.bind (run row27686Orientation.signs 41 0x826186b996b898b696718671762186b996b898b6617596718671762196b8617586717621617597838173975387a195417621983061a582738073a653765391436352537143a787a3527375a154a1a471a371) = box27686_30_gram2113_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826186b996b898b696718671762186b996b898b6617596718671762196b8617586717621617597838173975387a195417621983061a582738073a653765391436352537143a787a3527375a154a1a471a371 box27686_30_gram2113_run0_eq (box27686_30_gram2113_run32_eq)

def box27686_30_gram2113 : Tree 12 := .close 41 0x826186b996b898b696718671762186b996b898b6617596718671762196b8617586717621617597838173975387a195417621983061a582738073a653765391436352537143a787a3527375a154a1a471a371
private theorem box27686_30_gram2113_checked : box27686_30_gram2113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2111_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2113_run (by decide +kernel)

def box27686_30_gram2111 : Tree 12 := .split 9 0x637276536372217376536372327053717031 1 10 (102854215098939) box27686_30_gram2112 box27686_30_gram2113
private theorem box27686_30_gram2111_checked : box27686_30_gram2111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2110_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2111_run box27686_30_gram2111_left_eq box27686_30_gram2111_right_eq box27686_30_gram2112_checked box27686_30_gram2113_checked

private def box27686_30_gram2114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2110_right.bind (run row27686Orientation.signs 12 0x7653637276536372a2732173327032a7a072a37153717031))).map Grid.toRows)
private def box27686_30_gram2114_run0 : Option (Grid 12) := box27686_30_gram2114_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2114_run0_eq : (box27686_30_gram2110_right.bind (run row27686Orientation.signs 12 0x7653637276536372a2732173327032a7a072a37153717031)) = box27686_30_gram2114_run0 := by decide +kernel

private theorem box27686_30_gram2114_run : box27686_30_gram2110_right.bind (run row27686Orientation.signs 12 0x7653637276536372a2732173327032a7a072a37153717031) = box27686_30_gram2114_run0 :=
  box27686_30_gram2114_run0_eq

private def box27686_30_gram2114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2114_run0 0 0 1 10 (102854215098939) false).map Grid.toRows)
private def box27686_30_gram2114_left : Option (Grid 12) := box27686_30_gram2114_leftRows.map Grid.ofRows
private theorem box27686_30_gram2114_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2114_run0 0 0 1 10 (102854215098939) false = box27686_30_gram2114_left := by decide +kernel

private def box27686_30_gram2114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2114_run0 0 0 1 10 (102854215098939) true).map Grid.toRows)
private def box27686_30_gram2114_right : Option (Grid 12) := box27686_30_gram2114_rightRows.map Grid.ofRows
private theorem box27686_30_gram2114_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2114_run0 0 0 1 10 (102854215098939) true = box27686_30_gram2114_right := by decide +kernel

private def box27686_30_gram2115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2114_left.bind (run row27686Orientation.signs 17 0x21a061a5a6537653635263725273765363725371a0737653637287a175a154a1a371))).map Grid.toRows)
private def box27686_30_gram2115_run0 : Option (Grid 12) := box27686_30_gram2115_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2115_run0_eq : (box27686_30_gram2114_left.bind (run row27686Orientation.signs 17 0x21a061a5a6537653635263725273765363725371a0737653637287a175a154a1a371)) = box27686_30_gram2115_run0 := by decide +kernel

private theorem box27686_30_gram2115_run : box27686_30_gram2114_left.bind (run row27686Orientation.signs 17 0x21a061a5a6537653635263725273765363725371a0737653637287a175a154a1a371) = box27686_30_gram2115_run0 :=
  box27686_30_gram2115_run0_eq

private def box27686_30_gram2115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2115_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2115_left : Option (Grid 12) := box27686_30_gram2115_leftRows.map Grid.ofRows
private theorem box27686_30_gram2115_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2115_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2115_left := by decide +kernel

private def box27686_30_gram2115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2115_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2115_right : Option (Grid 12) := box27686_30_gram2115_rightRows.map Grid.ofRows
private theorem box27686_30_gram2115_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2115_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2115_right := by decide +kernel

private def box27686_30_gram2116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2115_left.bind (run row27686Orientation.signs 32 0x826186b996b8967586756175978386738573827381739843537143719541762198a084a021a03270a94084a743a761a5a67587a3a0738073a6539143a07275a154a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_30_gram2116_run0 : Option (Grid 12) := box27686_30_gram2116_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2116_run0_eq : (box27686_30_gram2115_left.bind (run row27686Orientation.signs 32 0x826186b996b8967586756175978386738573827381739843537143719541762198a084a021a03270a94084a743a761a5a67587a3a0738073a6539143a07275a154a1a4715471a371637153714371a2717031)) = box27686_30_gram2116_run0 := by decide +kernel

private def box27686_30_gram2116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2116_run0.bind (run row27686Orientation.signs 9 0x826186b996b8967586756175978386738573))).map Grid.toRows)
private def box27686_30_gram2116_run32 : Option (Grid 12) := box27686_30_gram2116_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2116_run32_eq : (box27686_30_gram2116_run0.bind (run row27686Orientation.signs 9 0x826186b996b8967586756175978386738573)) = box27686_30_gram2116_run32 := by decide +kernel

private theorem box27686_30_gram2116_run : box27686_30_gram2115_left.bind (run row27686Orientation.signs 41 0x826186b996b8967586756175978386738573827381739843537143719541762198a084a021a03270a94084a743a761a5a67587a3a0738073a6539143a07275a154a1a4715471a371637153714371a2717031) = box27686_30_gram2116_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826186b996b8967586756175978386738573827381739843537143719541762198a084a021a03270a94084a743a761a5a67587a3a0738073a6539143a07275a154a1a4715471a371637153714371a2717031 box27686_30_gram2116_run0_eq (box27686_30_gram2116_run32_eq)

def box27686_30_gram2116 : Tree 12 := .close 41 0x826186b996b8967586756175978386738573827381739843537143719541762198a084a021a03270a94084a743a761a5a67587a3a0738073a6539143a07275a154a1a4715471a371637153714371a2717031
private theorem box27686_30_gram2116_checked : box27686_30_gram2116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2115_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2116_run (by decide +kernel)

private def box27686_30_gram2117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2115_right.bind (run row27686Orientation.signs 32 0x86b996b898b686a5a675967598a385739753a971a67153719541762121a0a94098306175a97487a3a07380739143a07275a1a4715471a3714371a271973170317621))).map Grid.toRows)
private def box27686_30_gram2117_run0 : Option (Grid 12) := box27686_30_gram2117_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2117_run0_eq : (box27686_30_gram2115_right.bind (run row27686Orientation.signs 32 0x86b996b898b686a5a675967598a385739753a971a67153719541762121a0a94098306175a97487a3a07380739143a07275a1a4715471a3714371a271973170317621)) = box27686_30_gram2117_run0 := by decide +kernel

private def box27686_30_gram2117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2117_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_30_gram2117_run32 : Option (Grid 12) := box27686_30_gram2117_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2117_run32_eq : (box27686_30_gram2117_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_30_gram2117_run32 := by decide +kernel

private theorem box27686_30_gram2117_run : box27686_30_gram2115_right.bind (run row27686Orientation.signs 33 0x86b996b898b686a5a675967598a385739753a971a67153719541762121a0a94098306175a97487a3a07380739143a07275a1a4715471a3714371a271973170317621) = box27686_30_gram2117_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b686a5a675967598a385739753a971a67153719541762121a0a94098306175a97487a3a07380739143a07275a1a4715471a3714371a271973170317621 box27686_30_gram2117_run0_eq (box27686_30_gram2117_run32_eq)

def box27686_30_gram2117 : Tree 12 := .close 33 0x86b996b898b686a5a675967598a385739753a971a67153719541762121a0a94098306175a97487a3a07380739143a07275a1a4715471a3714371a271973170317621
private theorem box27686_30_gram2117_checked : box27686_30_gram2117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2115_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2117_run (by decide +kernel)

def box27686_30_gram2115 : Tree 12 := .split 17 0x21a061a5a6537653635263725273765363725371a0737653637287a175a154a1a371 1 7 (-35352679045231) box27686_30_gram2116 box27686_30_gram2117
private theorem box27686_30_gram2115_checked : box27686_30_gram2115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2114_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2115_run box27686_30_gram2115_left_eq box27686_30_gram2115_right_eq box27686_30_gram2116_checked box27686_30_gram2117_checked

private def box27686_30_gram2118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2114_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696718671762196b86175867176216175762161a59753a65376536352954121a097409830527381738073914363725371405143a732a787a3a073507375a154a150a1a471a371a271))).map Grid.toRows)
private def box27686_30_gram2118_run0 : Option (Grid 12) := box27686_30_gram2118_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2118_run0_eq : (box27686_30_gram2114_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696718671762196b86175867176216175762161a59753a65376536352954121a097409830527381738073914363725371405143a732a787a3a073507375a154a150a1a471a371a271)) = box27686_30_gram2118_run0 := by decide +kernel

private def box27686_30_gram2118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2118_run0.bind (run row27686Orientation.signs 10 0x70627681608186b996b898b696718671762196b8))).map Grid.toRows)
private def box27686_30_gram2118_run32 : Option (Grid 12) := box27686_30_gram2118_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2118_run32_eq : (box27686_30_gram2118_run0.bind (run row27686Orientation.signs 10 0x70627681608186b996b898b696718671762196b8)) = box27686_30_gram2118_run32 := by decide +kernel

private theorem box27686_30_gram2118_run : box27686_30_gram2114_right.bind (run row27686Orientation.signs 42 0x70627681608186b996b898b696718671762196b86175867176216175762161a59753a65376536352954121a097409830527381738073914363725371405143a732a787a3a073507375a154a150a1a471a371a271) = box27686_30_gram2118_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x70627681608186b996b898b696718671762196b86175867176216175762161a59753a65376536352954121a097409830527381738073914363725371405143a732a787a3a073507375a154a150a1a471a371a271 box27686_30_gram2118_run0_eq (box27686_30_gram2118_run32_eq)

def box27686_30_gram2118 : Tree 12 := .close 42 0x70627681608186b996b898b696718671762196b86175867176216175762161a59753a65376536352954121a097409830527381738073914363725371405143a732a787a3a073507375a154a150a1a471a371a271
private theorem box27686_30_gram2118_checked : box27686_30_gram2118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2114_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2118_run (by decide +kernel)

def box27686_30_gram2114 : Tree 12 := .split 12 0x7653637276536372a2732173327032a7a072a37153717031 1 10 (102854215098939) box27686_30_gram2115 box27686_30_gram2118
private theorem box27686_30_gram2114_checked : box27686_30_gram2114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2110_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2114_run box27686_30_gram2114_left_eq box27686_30_gram2114_right_eq box27686_30_gram2115_checked box27686_30_gram2118_checked

def box27686_30_gram2110 : Tree 12 := .split 1 0x75a1 3 7 (98063949202180) box27686_30_gram2111 box27686_30_gram2114
private theorem box27686_30_gram2110_checked : box27686_30_gram2110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2094_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2110_run box27686_30_gram2110_left_eq box27686_30_gram2110_right_eq box27686_30_gram2111_checked box27686_30_gram2114_checked

def box27686_30_gram2094 : Tree 12 := .split 0 0x0 1 7 (-40828986136859) box27686_30_gram2095 box27686_30_gram2110
theorem box27686_30_gram2094_checked : box27686_30_gram2094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2093_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2094_run box27686_30_gram2094_left_eq box27686_30_gram2094_right_eq box27686_30_gram2095_checked box27686_30_gram2110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
