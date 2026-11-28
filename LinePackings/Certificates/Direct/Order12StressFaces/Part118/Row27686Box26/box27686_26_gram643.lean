module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram642_left.bind (run row27686Orientation.signs 11 0x843140313270a0739853954391435471537143717031))).map Grid.toRows)
private def box27686_26_gram643_run0 : Option (Grid 12) := box27686_26_gram643_run0Rows.map Grid.ofRows
private theorem box27686_26_gram643_run0_eq : (box27686_26_gram642_left.bind (run row27686Orientation.signs 11 0x843140313270a0739853954391435471537143717031)) = box27686_26_gram643_run0 := by decide +kernel

private theorem box27686_26_gram643_run : box27686_26_gram642_left.bind (run row27686Orientation.signs 11 0x843140313270a0739853954391435471537143717031) = box27686_26_gram643_run0 :=
  box27686_26_gram643_run0_eq

private def box27686_26_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram643_run0 0 0 1 10 (129440497827532) false).map Grid.toRows)
private def box27686_26_gram643_left : Option (Grid 12) := box27686_26_gram643_leftRows.map Grid.ofRows
private theorem box27686_26_gram643_left_eq : splitChild? row27686Orientation.signs box27686_26_gram643_run0 0 0 1 10 (129440497827532) false = box27686_26_gram643_left := by decide +kernel

private def box27686_26_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram643_run0 0 0 1 10 (129440497827532) true).map Grid.toRows)
private def box27686_26_gram643_right : Option (Grid 12) := box27686_26_gram643_rightRows.map Grid.ofRows
private theorem box27686_26_gram643_right_eq : splitChild? row27686Orientation.signs box27686_26_gram643_run0 0 0 1 10 (129440497827532) true = box27686_26_gram643_right := by decide +kernel

private def box27686_26_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram643_left.bind (run row27686Orientation.signs 22 0x80418493984090a38493a9409840632080a38493a9836052809184715371a041504187a3527375a1a471a371))).map Grid.toRows)
private def box27686_26_gram644_run0 : Option (Grid 12) := box27686_26_gram644_run0Rows.map Grid.ofRows
private theorem box27686_26_gram644_run0_eq : (box27686_26_gram643_left.bind (run row27686Orientation.signs 22 0x80418493984090a38493a9409840632080a38493a9836052809184715371a041504187a3527375a1a471a371)) = box27686_26_gram644_run0 := by decide +kernel

private theorem box27686_26_gram644_run : box27686_26_gram643_left.bind (run row27686Orientation.signs 22 0x80418493984090a38493a9409840632080a38493a9836052809184715371a041504187a3527375a1a471a371) = box27686_26_gram644_run0 :=
  box27686_26_gram644_run0_eq

private def box27686_26_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram644_run0 0 0 3 7 (-21164083243294) false).map Grid.toRows)
private def box27686_26_gram644_left : Option (Grid 12) := box27686_26_gram644_leftRows.map Grid.ofRows
private theorem box27686_26_gram644_left_eq : splitChild? row27686Orientation.signs box27686_26_gram644_run0 0 0 3 7 (-21164083243294) false = box27686_26_gram644_left := by decide +kernel

private def box27686_26_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram644_run0 0 0 3 7 (-21164083243294) true).map Grid.toRows)
private def box27686_26_gram644_right : Option (Grid 12) := box27686_26_gram644_rightRows.map Grid.ofRows
private theorem box27686_26_gram644_right_eq : splitChild? row27686Orientation.signs box27686_26_gram644_run0 0 0 3 7 (-21164083243294) true = box27686_26_gram644_right := by decide +kernel

private def box27686_26_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram644_left.bind (run row27686Orientation.signs 32 0x819696a586a561a5a695a965a693965086b963b996b895b6b573857396a186b996b8a675b783763296a18741862186b9b39861a5a67598739573827391738173a65363526052763296a1a940974061a5a675b79490a387938493a983527391732173a6536352763253715031403132709840974097a387a375a390a380a3a98352736352a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram645_run0 : Option (Grid 12) := box27686_26_gram645_run0Rows.map Grid.ofRows
private theorem box27686_26_gram645_run0_eq : (box27686_26_gram644_left.bind (run row27686Orientation.signs 32 0x819696a586a561a5a695a965a693965086b963b996b895b6b573857396a186b996b8a675b783763296a18741862186b9b39861a5a67598739573827391738173a65363526052763296a1a940974061a5a675b79490a387938493a983527391732173a6536352763253715031403132709840974097a387a375a390a380a3a98352736352a3715371437170313270)) = box27686_26_gram645_run0 := by decide +kernel

private def box27686_26_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram645_run0.bind (run row27686Orientation.signs 32 0x819696a586a561a5a695a965a693965086b963b996b895b6b573857396a186b996b8a675b783763296a18741862186b9b39861a5a67598739573827391738173a65363526052763296a1a9409740))).map Grid.toRows)
private def box27686_26_gram645_run32 : Option (Grid 12) := box27686_26_gram645_run32Rows.map Grid.ofRows
private theorem box27686_26_gram645_run32_eq : (box27686_26_gram645_run0.bind (run row27686Orientation.signs 32 0x819696a586a561a5a695a965a693965086b963b996b895b6b573857396a186b996b8a675b783763296a18741862186b9b39861a5a67598739573827391738173a65363526052763296a1a9409740)) = box27686_26_gram645_run32 := by decide +kernel

private def box27686_26_gram645_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram645_run32.bind (run row27686Orientation.signs 7 0x819696a586a561a5a695a965a693))).map Grid.toRows)
private def box27686_26_gram645_run64 : Option (Grid 12) := box27686_26_gram645_run64Rows.map Grid.ofRows
private theorem box27686_26_gram645_run64_eq : (box27686_26_gram645_run32.bind (run row27686Orientation.signs 7 0x819696a586a561a5a695a965a693)) = box27686_26_gram645_run64 := by decide +kernel

private theorem box27686_26_gram645_run : box27686_26_gram644_left.bind (run row27686Orientation.signs 71 0x819696a586a561a5a695a965a693965086b963b996b895b6b573857396a186b996b8a675b783763296a18741862186b9b39861a5a67598739573827391738173a65363526052763296a1a940974061a5a675b79490a387938493a983527391732173a6536352763253715031403132709840974097a387a375a390a380a3a98352736352a3715371437170313270) = box27686_26_gram645_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x819696a586a561a5a695a965a693965086b963b996b895b6b573857396a186b996b8a675b783763296a18741862186b9b39861a5a67598739573827391738173a65363526052763296a1a940974061a5a675b79490a387938493a983527391732173a6536352763253715031403132709840974097a387a375a390a380a3a98352736352a3715371437170313270 box27686_26_gram645_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x819696a586a561a5a695a965a693965086b963b996b895b6b573857396a186b996b8a675b783763296a18741862186b9b39861a5a67598739573827391738173a65363526052763296a1a9409740 box27686_26_gram645_run32_eq (box27686_26_gram645_run64_eq))

def box27686_26_gram645 : Tree 12 := .close 71 0x819696a586a561a5a695a965a693965086b963b996b895b6b573857396a186b996b8a675b783763296a18741862186b9b39861a5a67598739573827391738173a65363526052763296a1a940974061a5a675b79490a387938493a983527391732173a6536352763253715031403132709840974097a387a375a390a380a3a98352736352a3715371437170313270
private theorem box27686_26_gram645_checked : box27686_26_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram644_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram645_run (by decide +kernel)

private def box27686_26_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram644_right.bind (run row27686Orientation.signs 32 0x86919681862186b996b898b696a561a5a69382738173956296a163718741862186b996b861a5a675957382738173a6536352763296a18621914061a5a67592a387938493a9839873a2738273527381732173a653635287413270a940974087a384935273a073a3719731703132709840))).map Grid.toRows)
private def box27686_26_gram646_run0 : Option (Grid 12) := box27686_26_gram646_run0Rows.map Grid.ofRows
private theorem box27686_26_gram646_run0_eq : (box27686_26_gram644_right.bind (run row27686Orientation.signs 32 0x86919681862186b996b898b696a561a5a69382738173956296a163718741862186b996b861a5a675957382738173a6536352763296a18621914061a5a67592a387938493a9839873a2738273527381732173a653635287413270a940974087a384935273a073a3719731703132709840)) = box27686_26_gram646_run0 := by decide +kernel

private def box27686_26_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram646_run0.bind (run row27686Orientation.signs 24 0x86919681862186b996b898b696a561a5a69382738173956296a163718741862186b996b861a5a675957382738173a653))).map Grid.toRows)
private def box27686_26_gram646_run32 : Option (Grid 12) := box27686_26_gram646_run32Rows.map Grid.ofRows
private theorem box27686_26_gram646_run32_eq : (box27686_26_gram646_run0.bind (run row27686Orientation.signs 24 0x86919681862186b996b898b696a561a5a69382738173956296a163718741862186b996b861a5a675957382738173a653)) = box27686_26_gram646_run32 := by decide +kernel

private theorem box27686_26_gram646_run : box27686_26_gram644_right.bind (run row27686Orientation.signs 56 0x86919681862186b996b898b696a561a5a69382738173956296a163718741862186b996b861a5a675957382738173a6536352763296a18621914061a5a67592a387938493a9839873a2738273527381732173a653635287413270a940974087a384935273a073a3719731703132709840) = box27686_26_gram646_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x86919681862186b996b898b696a561a5a69382738173956296a163718741862186b996b861a5a675957382738173a6536352763296a18621914061a5a67592a387938493a9839873a2738273527381732173a653635287413270a940974087a384935273a073a3719731703132709840 box27686_26_gram646_run0_eq (box27686_26_gram646_run32_eq)

def box27686_26_gram646 : Tree 12 := .close 56 0x86919681862186b996b898b696a561a5a69382738173956296a163718741862186b996b861a5a675957382738173a6536352763296a18621914061a5a67592a387938493a9839873a2738273527381732173a653635287413270a940974087a384935273a073a3719731703132709840
private theorem box27686_26_gram646_checked : box27686_26_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram644_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram646_run (by decide +kernel)

def box27686_26_gram644 : Tree 12 := .split 22 0x80418493984090a38493a9409840632080a38493a9836052809184715371a041504187a3527375a1a471a371 3 7 (-21164083243294) box27686_26_gram645 box27686_26_gram646
private theorem box27686_26_gram644_checked : box27686_26_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram643_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram644_run box27686_26_gram644_left_eq box27686_26_gram644_right_eq box27686_26_gram645_checked box27686_26_gram646_checked

private def box27686_26_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram643_right.bind (run row27686Orientation.signs 11 0x632080a384936052847187a35273507375a1a471a371))).map Grid.toRows)
private def box27686_26_gram647_run0 : Option (Grid 12) := box27686_26_gram647_run0Rows.map Grid.ofRows
private theorem box27686_26_gram647_run0_eq : (box27686_26_gram643_right.bind (run row27686Orientation.signs 11 0x632080a384936052847187a35273507375a1a471a371)) = box27686_26_gram647_run0 := by decide +kernel

private theorem box27686_26_gram647_run : box27686_26_gram643_right.bind (run row27686Orientation.signs 11 0x632080a384936052847187a35273507375a1a471a371) = box27686_26_gram647_run0 :=
  box27686_26_gram647_run0_eq

private def box27686_26_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram647_run0 0 0 3 7 (-21164083243294) false).map Grid.toRows)
private def box27686_26_gram647_left : Option (Grid 12) := box27686_26_gram647_leftRows.map Grid.ofRows
private theorem box27686_26_gram647_left_eq : splitChild? row27686Orientation.signs box27686_26_gram647_run0 0 0 3 7 (-21164083243294) false = box27686_26_gram647_left := by decide +kernel

private def box27686_26_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram647_run0 0 0 3 7 (-21164083243294) true).map Grid.toRows)
private def box27686_26_gram647_right : Option (Grid 12) := box27686_26_gram647_rightRows.map Grid.ofRows
private theorem box27686_26_gram647_right_eq : splitChild? row27686Orientation.signs box27686_26_gram647_run0 0 0 3 7 (-21164083243294) true = box27686_26_gram647_right := by decide +kernel

private def box27686_26_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram647_left.bind (run row27686Orientation.signs 15 0x76326352605250315273537140313270984075a384938073437170319840))).map Grid.toRows)
private def box27686_26_gram648_run0 : Option (Grid 12) := box27686_26_gram648_run0Rows.map Grid.ofRows
private theorem box27686_26_gram648_run0_eq : (box27686_26_gram647_left.bind (run row27686Orientation.signs 15 0x76326352605250315273537140313270984075a384938073437170319840)) = box27686_26_gram648_run0 := by decide +kernel

private theorem box27686_26_gram648_run : box27686_26_gram647_left.bind (run row27686Orientation.signs 15 0x76326352605250315273537140313270984075a384938073437170319840) = box27686_26_gram648_run0 :=
  box27686_26_gram648_run0_eq

private def box27686_26_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram648_run0 0 0 1 7 (-89933002526627) false).map Grid.toRows)
private def box27686_26_gram648_left : Option (Grid 12) := box27686_26_gram648_leftRows.map Grid.ofRows
private theorem box27686_26_gram648_left_eq : splitChild? row27686Orientation.signs box27686_26_gram648_run0 0 0 1 7 (-89933002526627) false = box27686_26_gram648_left := by decide +kernel

private def box27686_26_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram648_run0 0 0 1 7 (-89933002526627) true).map Grid.toRows)
private def box27686_26_gram648_right : Option (Grid 12) := box27686_26_gram648_rightRows.map Grid.ofRows
private theorem box27686_26_gram648_right_eq : splitChild? row27686Orientation.signs box27686_26_gram648_run0 0 0 1 7 (-89933002526627) true = box27686_26_gram648_right := by decide +kernel

private def box27686_26_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram648_left.bind (run row27686Orientation.signs 32 0x549395629652529692a396739573a27352737653635276325471537197413270a94097409140961061a575a3a9835273a073a6539143904375a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_26_gram649_run0 : Option (Grid 12) := box27686_26_gram649_run0Rows.map Grid.ofRows
private theorem box27686_26_gram649_run0_eq : (box27686_26_gram648_left.bind (run row27686Orientation.signs 32 0x549395629652529692a396739573a27352737653635276325471537197413270a94097409140961061a575a3a9835273a073a6539143904375a1a471a37163715371437197317031)) = box27686_26_gram649_run0 := by decide +kernel

private def box27686_26_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram649_run0.bind (run row27686Orientation.signs 4 0x5493956296525296))).map Grid.toRows)
private def box27686_26_gram649_run32 : Option (Grid 12) := box27686_26_gram649_run32Rows.map Grid.ofRows
private theorem box27686_26_gram649_run32_eq : (box27686_26_gram649_run0.bind (run row27686Orientation.signs 4 0x5493956296525296)) = box27686_26_gram649_run32 := by decide +kernel

private theorem box27686_26_gram649_run : box27686_26_gram648_left.bind (run row27686Orientation.signs 36 0x549395629652529692a396739573a27352737653635276325471537197413270a94097409140961061a575a3a9835273a073a6539143904375a1a471a37163715371437197317031) = box27686_26_gram649_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x549395629652529692a396739573a27352737653635276325471537197413270a94097409140961061a575a3a9835273a073a6539143904375a1a471a37163715371437197317031 box27686_26_gram649_run0_eq (box27686_26_gram649_run32_eq)

def box27686_26_gram649 : Tree 12 := .close 36 0x549395629652529692a396739573a27352737653635276325471537197413270a94097409140961061a575a3a9835273a073a6539143904375a1a471a37163715371437197317031
private theorem box27686_26_gram649_checked : box27686_26_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram648_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram649_run (by decide +kernel)

private def box27686_26_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram648_right.bind (run row27686Orientation.signs 32 0x9354549395629652529696a392a39573a27352736352547197413270a94097409140961061a5a6755273a073a6539143904375a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_26_gram650_run0 : Option (Grid 12) := box27686_26_gram650_run0Rows.map Grid.ofRows
private theorem box27686_26_gram650_run0_eq : (box27686_26_gram648_right.bind (run row27686Orientation.signs 32 0x9354549395629652529696a392a39573a27352736352547197413270a94097409140961061a5a6755273a073a6539143904375a1a471a37163715371437197317031)) = box27686_26_gram650_run0 := by decide +kernel

private def box27686_26_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram650_run0.bind (run row27686Orientation.signs 1 0x9354))).map Grid.toRows)
private def box27686_26_gram650_run32 : Option (Grid 12) := box27686_26_gram650_run32Rows.map Grid.ofRows
private theorem box27686_26_gram650_run32_eq : (box27686_26_gram650_run0.bind (run row27686Orientation.signs 1 0x9354)) = box27686_26_gram650_run32 := by decide +kernel

private theorem box27686_26_gram650_run : box27686_26_gram648_right.bind (run row27686Orientation.signs 33 0x9354549395629652529696a392a39573a27352736352547197413270a94097409140961061a5a6755273a073a6539143904375a1a471a37163715371437197317031) = box27686_26_gram650_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x9354549395629652529696a392a39573a27352736352547197413270a94097409140961061a5a6755273a073a6539143904375a1a471a37163715371437197317031 box27686_26_gram650_run0_eq (box27686_26_gram650_run32_eq)

def box27686_26_gram650 : Tree 12 := .close 33 0x9354549395629652529696a392a39573a27352736352547197413270a94097409140961061a5a6755273a073a6539143904375a1a471a37163715371437197317031
private theorem box27686_26_gram650_checked : box27686_26_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram648_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram650_run (by decide +kernel)

def box27686_26_gram648 : Tree 12 := .split 15 0x76326352605250315273537140313270984075a384938073437170319840 1 7 (-89933002526627) box27686_26_gram649 box27686_26_gram650
private theorem box27686_26_gram648_checked : box27686_26_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram647_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram648_run box27686_26_gram648_left_eq box27686_26_gram648_right_eq box27686_26_gram649_checked box27686_26_gram650_checked

private def box27686_26_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram647_right.bind (run row27686Orientation.signs 14 0x60527632527363523270a940984084935273a0738073507370319840))).map Grid.toRows)
private def box27686_26_gram651_run0 : Option (Grid 12) := box27686_26_gram651_run0Rows.map Grid.ofRows
private theorem box27686_26_gram651_run0_eq : (box27686_26_gram647_right.bind (run row27686Orientation.signs 14 0x60527632527363523270a940984084935273a0738073507370319840)) = box27686_26_gram651_run0 := by decide +kernel

private theorem box27686_26_gram651_run : box27686_26_gram647_right.bind (run row27686Orientation.signs 14 0x60527632527363523270a940984084935273a0738073507370319840) = box27686_26_gram651_run0 :=
  box27686_26_gram651_run0_eq

private def box27686_26_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram651_run0 0 0 1 7 (-89933002526627) false).map Grid.toRows)
private def box27686_26_gram651_left : Option (Grid 12) := box27686_26_gram651_leftRows.map Grid.ofRows
private theorem box27686_26_gram651_left_eq : splitChild? row27686Orientation.signs box27686_26_gram651_run0 0 0 1 7 (-89933002526627) false = box27686_26_gram651_left := by decide +kernel

private def box27686_26_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram651_run0 0 0 1 7 (-89933002526627) true).map Grid.toRows)
private def box27686_26_gram651_right : Option (Grid 12) := box27686_26_gram651_rightRows.map Grid.ofRows
private theorem box27686_26_gram651_right_eq : splitChild? row27686Orientation.signs box27686_26_gram651_run0 0 0 1 7 (-89933002526627) true = box27686_26_gram651_right := by decide +kernel

private def box27686_26_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram651_left.bind (run row27686Orientation.signs 32 0x549395629652529692a396739573a2735273769263527632547192a03270a9409740961061a575a392a390a3a983a2735273a073a6539143635275a1a471a37163715371437197317031))).map Grid.toRows)
private def box27686_26_gram652_run0 : Option (Grid 12) := box27686_26_gram652_run0Rows.map Grid.ofRows
private theorem box27686_26_gram652_run0_eq : (box27686_26_gram651_left.bind (run row27686Orientation.signs 32 0x549395629652529692a396739573a2735273769263527632547192a03270a9409740961061a575a392a390a3a983a2735273a073a6539143635275a1a471a37163715371437197317031)) = box27686_26_gram652_run0 := by decide +kernel

private def box27686_26_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram652_run0.bind (run row27686Orientation.signs 5 0x549395629652529692a3))).map Grid.toRows)
private def box27686_26_gram652_run32 : Option (Grid 12) := box27686_26_gram652_run32Rows.map Grid.ofRows
private theorem box27686_26_gram652_run32_eq : (box27686_26_gram652_run0.bind (run row27686Orientation.signs 5 0x549395629652529692a3)) = box27686_26_gram652_run32 := by decide +kernel

private theorem box27686_26_gram652_run : box27686_26_gram651_left.bind (run row27686Orientation.signs 37 0x549395629652529692a396739573a2735273769263527632547192a03270a9409740961061a575a392a390a3a983a2735273a073a6539143635275a1a471a37163715371437197317031) = box27686_26_gram652_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x549395629652529692a396739573a2735273769263527632547192a03270a9409740961061a575a392a390a3a983a2735273a073a6539143635275a1a471a37163715371437197317031 box27686_26_gram652_run0_eq (box27686_26_gram652_run32_eq)

def box27686_26_gram652 : Tree 12 := .close 37 0x549395629652529692a396739573a2735273769263527632547192a03270a9409740961061a575a392a390a3a983a2735273a073a6539143635275a1a471a37163715371437197317031
private theorem box27686_26_gram652_checked : box27686_26_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram651_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram652_run (by decide +kernel)

private def box27686_26_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram651_right.bind (run row27686Orientation.signs 32 0x529696a592a3a6939573a273956263525371a62196216321a940974091409610321061a575a392a390a3a27352732173a653635260525371503140313270a940a0739143904375a1a471a371437197417031))).map Grid.toRows)
private def box27686_26_gram653_run0 : Option (Grid 12) := box27686_26_gram653_run0Rows.map Grid.ofRows
private theorem box27686_26_gram653_run0_eq : (box27686_26_gram651_right.bind (run row27686Orientation.signs 32 0x529696a592a3a6939573a273956263525371a62196216321a940974091409610321061a575a392a390a3a27352732173a653635260525371503140313270a940a0739143904375a1a471a371437197417031)) = box27686_26_gram653_run0 := by decide +kernel

private def box27686_26_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram653_run0.bind (run row27686Orientation.signs 9 0x529696a592a3a6939573a273956263525371))).map Grid.toRows)
private def box27686_26_gram653_run32 : Option (Grid 12) := box27686_26_gram653_run32Rows.map Grid.ofRows
private theorem box27686_26_gram653_run32_eq : (box27686_26_gram653_run0.bind (run row27686Orientation.signs 9 0x529696a592a3a6939573a273956263525371)) = box27686_26_gram653_run32 := by decide +kernel

private theorem box27686_26_gram653_run : box27686_26_gram651_right.bind (run row27686Orientation.signs 41 0x529696a592a3a6939573a273956263525371a62196216321a940974091409610321061a575a392a390a3a27352732173a653635260525371503140313270a940a0739143904375a1a471a371437197417031) = box27686_26_gram653_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x529696a592a3a6939573a273956263525371a62196216321a940974091409610321061a575a392a390a3a27352732173a653635260525371503140313270a940a0739143904375a1a471a371437197417031 box27686_26_gram653_run0_eq (box27686_26_gram653_run32_eq)

def box27686_26_gram653 : Tree 12 := .close 41 0x529696a592a3a6939573a273956263525371a62196216321a940974091409610321061a575a392a390a3a27352732173a653635260525371503140313270a940a0739143904375a1a471a371437197417031
private theorem box27686_26_gram653_checked : box27686_26_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram651_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram653_run (by decide +kernel)

def box27686_26_gram651 : Tree 12 := .split 14 0x60527632527363523270a940984084935273a0738073507370319840 1 7 (-89933002526627) box27686_26_gram652 box27686_26_gram653
private theorem box27686_26_gram651_checked : box27686_26_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram647_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram651_run box27686_26_gram651_left_eq box27686_26_gram651_right_eq box27686_26_gram652_checked box27686_26_gram653_checked

def box27686_26_gram647 : Tree 12 := .split 11 0x632080a384936052847187a35273507375a1a471a371 3 7 (-21164083243294) box27686_26_gram648 box27686_26_gram651
private theorem box27686_26_gram647_checked : box27686_26_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram643_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram647_run box27686_26_gram647_left_eq box27686_26_gram647_right_eq box27686_26_gram648_checked box27686_26_gram651_checked

def box27686_26_gram643 : Tree 12 := .split 11 0x843140313270a0739853954391435471537143717031 1 10 (129440497827532) box27686_26_gram644 box27686_26_gram647
theorem box27686_26_gram643_checked : box27686_26_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram642_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram643_run box27686_26_gram643_left_eq box27686_26_gram643_right_eq box27686_26_gram644_checked box27686_26_gram647_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
