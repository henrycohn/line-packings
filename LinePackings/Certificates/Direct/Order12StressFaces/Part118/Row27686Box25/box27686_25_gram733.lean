module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_25_gram733_run : box27686_25_gram732_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram732_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram732_left

private def box27686_25_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram732_left 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram733_left : Option (Grid 12) := box27686_25_gram733_leftRows.map Grid.ofRows
private theorem box27686_25_gram733_left_eq : splitChild? row27686Orientation.signs box27686_25_gram732_left 0 0 1 7 (-83839848594067) false = box27686_25_gram733_left := by decide +kernel

private def box27686_25_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram732_left 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram733_right : Option (Grid 12) := box27686_25_gram733_rightRows.map Grid.ofRows
private theorem box27686_25_gram733_right_eq : splitChild? row27686Orientation.signs box27686_25_gram732_left 0 0 1 7 (-83839848594067) true = box27686_25_gram733_right := by decide +kernel

private def box27686_25_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram733_left.bind (run row27686Orientation.signs 13 0x985395435471537175a385734031327087a3a371537143717031))).map Grid.toRows)
private def box27686_25_gram734_run0 : Option (Grid 12) := box27686_25_gram734_run0Rows.map Grid.ofRows
private theorem box27686_25_gram734_run0_eq : (box27686_25_gram733_left.bind (run row27686Orientation.signs 13 0x985395435471537175a385734031327087a3a371537143717031)) = box27686_25_gram734_run0 := by decide +kernel

private theorem box27686_25_gram734_run : box27686_25_gram733_left.bind (run row27686Orientation.signs 13 0x985395435471537175a385734031327087a3a371537143717031) = box27686_25_gram734_run0 :=
  box27686_25_gram734_run0_eq

private def box27686_25_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram734_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram734_left : Option (Grid 12) := box27686_25_gram734_leftRows.map Grid.ofRows
private theorem box27686_25_gram734_left_eq : splitChild? row27686Orientation.signs box27686_25_gram734_run0 0 0 1 10 (129175673960916) false = box27686_25_gram734_left := by decide +kernel

private def box27686_25_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram734_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram734_right : Option (Grid 12) := box27686_25_gram734_rightRows.map Grid.ofRows
private theorem box27686_25_gram734_right_eq : splitChild? row27686Orientation.signs box27686_25_gram734_run0 0 0 1 10 (129175673960916) true = box27686_25_gram734_right := by decide +kernel

private def box27686_25_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram734_left.bind (run row27686Orientation.signs 32 0x827381738741817384718741a94061a590a38173a6536352527321738471a051874132709740632090a38493a9838173a0735073605270515031984097a387a3847154715371a341a940a675847587a380a384935273a073507387a185a175a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram735_run0 : Option (Grid 12) := box27686_25_gram735_run0Rows.map Grid.ofRows
private theorem box27686_25_gram735_run0_eq : (box27686_25_gram734_left.bind (run row27686Orientation.signs 32 0x827381738741817384718741a94061a590a38173a6536352527321738471a051874132709740632090a38493a9838173a0735073605270515031984097a387a3847154715371a341a940a675847587a380a384935273a073507387a185a175a154a1a471a371)) = box27686_25_gram735_run0 := by decide +kernel

private def box27686_25_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram735_run0.bind (run row27686Orientation.signs 19 0x827381738741817384718741a94061a590a38173a6536352527321738471a051874132709740))).map Grid.toRows)
private def box27686_25_gram735_run32 : Option (Grid 12) := box27686_25_gram735_run32Rows.map Grid.ofRows
private theorem box27686_25_gram735_run32_eq : (box27686_25_gram735_run0.bind (run row27686Orientation.signs 19 0x827381738741817384718741a94061a590a38173a6536352527321738471a051874132709740)) = box27686_25_gram735_run32 := by decide +kernel

private theorem box27686_25_gram735_run : box27686_25_gram734_left.bind (run row27686Orientation.signs 51 0x827381738741817384718741a94061a590a38173a6536352527321738471a051874132709740632090a38493a9838173a0735073605270515031984097a387a3847154715371a341a940a675847587a380a384935273a073507387a185a175a154a1a471a371) = box27686_25_gram735_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x827381738741817384718741a94061a590a38173a6536352527321738471a051874132709740632090a38493a9838173a0735073605270515031984097a387a3847154715371a341a940a675847587a380a384935273a073507387a185a175a154a1a471a371 box27686_25_gram735_run0_eq (box27686_25_gram735_run32_eq)

private def box27686_25_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram735_run32 0 0 3 7 (1974459048816) false).map Grid.toRows)
private def box27686_25_gram735_left : Option (Grid 12) := box27686_25_gram735_leftRows.map Grid.ofRows
private theorem box27686_25_gram735_left_eq : splitChild? row27686Orientation.signs box27686_25_gram735_run32 0 0 3 7 (1974459048816) false = box27686_25_gram735_left := by decide +kernel

private def box27686_25_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram735_run32 0 0 3 7 (1974459048816) true).map Grid.toRows)
private def box27686_25_gram735_right : Option (Grid 12) := box27686_25_gram735_rightRows.map Grid.ofRows
private theorem box27686_25_gram735_right_eq : splitChild? row27686Orientation.signs box27686_25_gram735_run32 0 0 3 7 (1974459048816) true = box27686_25_gram735_right := by decide +kernel

private def box27686_25_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram735_left.bind (run row27686Orientation.signs 32 0x93a8a39898b696a5957498a3a693a9839783956263529671a341862192a03270a94063b996b8b39861a5917498a397a387a392a382a3a9839873a2738273527381732173a073a65376536352a371537143718741703186213270))).map Grid.toRows)
private def box27686_25_gram736_run0 : Option (Grid 12) := box27686_25_gram736_run0Rows.map Grid.ofRows
private theorem box27686_25_gram736_run0_eq : (box27686_25_gram735_left.bind (run row27686Orientation.signs 32 0x93a8a39898b696a5957498a3a693a9839783956263529671a341862192a03270a94063b996b8b39861a5917498a397a387a392a382a3a9839873a2738273527381732173a073a65376536352a371537143718741703186213270)) = box27686_25_gram736_run0 := by decide +kernel

private def box27686_25_gram736_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram736_run0.bind (run row27686Orientation.signs 13 0x93a8a39898b696a5957498a3a693a9839783956263529671a341))).map Grid.toRows)
private def box27686_25_gram736_run32 : Option (Grid 12) := box27686_25_gram736_run32Rows.map Grid.ofRows
private theorem box27686_25_gram736_run32_eq : (box27686_25_gram736_run0.bind (run row27686Orientation.signs 13 0x93a8a39898b696a5957498a3a693a9839783956263529671a341)) = box27686_25_gram736_run32 := by decide +kernel

private theorem box27686_25_gram736_run : box27686_25_gram735_left.bind (run row27686Orientation.signs 45 0x93a8a39898b696a5957498a3a693a9839783956263529671a341862192a03270a94063b996b8b39861a5917498a397a387a392a382a3a9839873a2738273527381732173a073a65376536352a371537143718741703186213270) = box27686_25_gram736_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x93a8a39898b696a5957498a3a693a9839783956263529671a341862192a03270a94063b996b8b39861a5917498a397a387a392a382a3a9839873a2738273527381732173a073a65376536352a371537143718741703186213270 box27686_25_gram736_run0_eq (box27686_25_gram736_run32_eq)

def box27686_25_gram736 : Tree 12 := .close 45 0x93a8a39898b696a5957498a3a693a9839783956263529671a341862192a03270a94063b996b8b39861a5917498a397a387a392a382a3a9839873a2738273527381732173a073a65376536352a371537143718741703186213270
private theorem box27686_25_gram736_checked : box27686_25_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram735_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram736_run (by decide +kernel)

private def box27686_25_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram735_right.bind (run row27686Orientation.signs 23 0x529696a5957496a3a693978395626352327063b996b8b39898a387a392a3a9839873a2735273a371703186213270))).map Grid.toRows)
private def box27686_25_gram737_run0 : Option (Grid 12) := box27686_25_gram737_run0Rows.map Grid.ofRows
private theorem box27686_25_gram737_run0_eq : (box27686_25_gram735_right.bind (run row27686Orientation.signs 23 0x529696a5957496a3a693978395626352327063b996b8b39898a387a392a3a9839873a2735273a371703186213270)) = box27686_25_gram737_run0 := by decide +kernel

private theorem box27686_25_gram737_run : box27686_25_gram735_right.bind (run row27686Orientation.signs 23 0x529696a5957496a3a693978395626352327063b996b8b39898a387a392a3a9839873a2735273a371703186213270) = box27686_25_gram737_run0 :=
  box27686_25_gram737_run0_eq

def box27686_25_gram737 : Tree 12 := .close 23 0x529696a5957496a3a693978395626352327063b996b8b39898a387a392a3a9839873a2735273a371703186213270
private theorem box27686_25_gram737_checked : box27686_25_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram735_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram737_run (by decide +kernel)

def box27686_25_gram735 : Tree 12 := .split 51 0x827381738741817384718741a94061a590a38173a6536352527321738471a051874132709740632090a38493a9838173a0735073605270515031984097a387a3847154715371a341a940a675847587a380a384935273a073507387a185a175a154a1a471a371 3 7 (1974459048816) box27686_25_gram736 box27686_25_gram737
private theorem box27686_25_gram735_checked : box27686_25_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram734_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram735_run box27686_25_gram735_left_eq box27686_25_gram735_right_eq box27686_25_gram736_checked box27686_25_gram737_checked

private def box27686_25_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram734_right.bind (run row27686Orientation.signs 25 0x984090a3849398408493a98380738471a9409840632087a3849360528471a051a34184a752738073507387a175a154a1a471))).map Grid.toRows)
private def box27686_25_gram738_run0 : Option (Grid 12) := box27686_25_gram738_run0Rows.map Grid.ofRows
private theorem box27686_25_gram738_run0_eq : (box27686_25_gram734_right.bind (run row27686Orientation.signs 25 0x984090a3849398408493a98380738471a9409840632087a3849360528471a051a34184a752738073507387a175a154a1a471)) = box27686_25_gram738_run0 := by decide +kernel

private theorem box27686_25_gram738_run : box27686_25_gram734_right.bind (run row27686Orientation.signs 25 0x984090a3849398408493a98380738471a9409840632087a3849360528471a051a34184a752738073507387a175a154a1a471) = box27686_25_gram738_run0 :=
  box27686_25_gram738_run0_eq

private def box27686_25_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram738_run0 0 0 3 7 (1974459048816) false).map Grid.toRows)
private def box27686_25_gram738_left : Option (Grid 12) := box27686_25_gram738_leftRows.map Grid.ofRows
private theorem box27686_25_gram738_left_eq : splitChild? row27686Orientation.signs box27686_25_gram738_run0 0 0 3 7 (1974459048816) false = box27686_25_gram738_left := by decide +kernel

private def box27686_25_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram738_run0 0 0 3 7 (1974459048816) true).map Grid.toRows)
private def box27686_25_gram738_right : Option (Grid 12) := box27686_25_gram738_rightRows.map Grid.ofRows
private theorem box27686_25_gram738_right_eq : splitChild? row27686Orientation.signs box27686_25_gram738_run0 0 0 3 7 (1974459048816) true = box27686_25_gram738_right := by decide +kernel

private def box27686_25_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram738_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a675765376326352a9409873a27352732173a073a653635284715371a34140313270974097a387a375a390a38493a9835273a0739143a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram739_run0 : Option (Grid 12) := box27686_25_gram739_run0Rows.map Grid.ofRows
private theorem box27686_25_gram739_run0_eq : (box27686_25_gram738_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a675765376326352a9409873a27352732173a073a653635284715371a34140313270974097a387a375a390a38493a9835273a0739143a3715371437170313270)) = box27686_25_gram739_run0 := by decide +kernel

private def box27686_25_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram739_run0.bind (run row27686Orientation.signs 13 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_25_gram739_run32 : Option (Grid 12) := box27686_25_gram739_run32Rows.map Grid.ofRows
private theorem box27686_25_gram739_run32_eq : (box27686_25_gram739_run0.bind (run row27686Orientation.signs 13 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5)) = box27686_25_gram739_run32 := by decide +kernel

private theorem box27686_25_gram739_run : box27686_25_gram738_left.bind (run row27686Orientation.signs 45 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a675765376326352a9409873a27352732173a073a653635284715371a34140313270974097a387a375a390a38493a9835273a0739143a3715371437170313270) = box27686_25_gram739_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a675765376326352a9409873a27352732173a073a653635284715371a34140313270974097a387a375a390a38493a9835273a0739143a3715371437170313270 box27686_25_gram739_run0_eq (box27686_25_gram739_run32_eq)

private def box27686_25_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram739_run32 0 0 1 7 (-89510335018366) false).map Grid.toRows)
private def box27686_25_gram739_left : Option (Grid 12) := box27686_25_gram739_leftRows.map Grid.ofRows
private theorem box27686_25_gram739_left_eq : splitChild? row27686Orientation.signs box27686_25_gram739_run32 0 0 1 7 (-89510335018366) false = box27686_25_gram739_left := by decide +kernel

private def box27686_25_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram739_run32 0 0 1 7 (-89510335018366) true).map Grid.toRows)
private def box27686_25_gram739_right : Option (Grid 12) := box27686_25_gram739_rightRows.map Grid.ofRows
private theorem box27686_25_gram739_right_eq : splitChild? row27686Orientation.signs box27686_25_gram739_run32 0 0 1 7 (-89510335018366) true = box27686_25_gram739_right := by decide +kernel

private def box27686_25_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram739_left.bind (run row27686Orientation.signs 32 0x93a8a39898b698a398739673769263527632862192a082703270a940974086b987a396a390a380a3a983a2738273527381732173a073807375a19671a471a371637187417031))).map Grid.toRows)
private def box27686_25_gram740_run0 : Option (Grid 12) := box27686_25_gram740_run0Rows.map Grid.ofRows
private theorem box27686_25_gram740_run0_eq : (box27686_25_gram739_left.bind (run row27686Orientation.signs 32 0x93a8a39898b698a398739673769263527632862192a082703270a940974086b987a396a390a380a3a983a2738273527381732173a073807375a19671a471a371637187417031)) = box27686_25_gram740_run0 := by decide +kernel

private def box27686_25_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram740_run0.bind (run row27686Orientation.signs 3 0x93a8a39898b6))).map Grid.toRows)
private def box27686_25_gram740_run32 : Option (Grid 12) := box27686_25_gram740_run32Rows.map Grid.ofRows
private theorem box27686_25_gram740_run32_eq : (box27686_25_gram740_run0.bind (run row27686Orientation.signs 3 0x93a8a39898b6)) = box27686_25_gram740_run32 := by decide +kernel

private theorem box27686_25_gram740_run : box27686_25_gram739_left.bind (run row27686Orientation.signs 35 0x93a8a39898b698a398739673769263527632862192a082703270a940974086b987a396a390a380a3a983a2738273527381732173a073807375a19671a471a371637187417031) = box27686_25_gram740_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x93a8a39898b698a398739673769263527632862192a082703270a940974086b987a396a390a380a3a983a2738273527381732173a073807375a19671a471a371637187417031 box27686_25_gram740_run0_eq (box27686_25_gram740_run32_eq)

def box27686_25_gram740 : Tree 12 := .close 35 0x93a8a39898b698a398739673769263527632862192a082703270a940974086b987a396a390a380a3a983a2738273527381732173a073807375a19671a471a371637187417031
private theorem box27686_25_gram740_checked : box27686_25_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram739_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram740_run (by decide +kernel)

private def box27686_25_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram739_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a685987396738573769263527632857153718741862192a082703270a940974086b961a597a387a396a375a390a380a38493a983a2738273527381732173a0738073635275a19671a4718471a37163715371437187417031a621))).map Grid.toRows)
private def box27686_25_gram741_run0 : Option (Grid 12) := box27686_25_gram741_run0Rows.map Grid.ofRows
private theorem box27686_25_gram741_run0_eq : (box27686_25_gram739_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a685987396738573769263527632857153718741862192a082703270a940974086b961a597a387a396a375a390a380a38493a983a2738273527381732173a0738073635275a19671a4718471a37163715371437187417031a621)) = box27686_25_gram741_run0 := by decide +kernel

private def box27686_25_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram741_run0.bind (run row27686Orientation.signs 16 0x63a996b898b6a685987396738573769263527632857153718741862192a08270))).map Grid.toRows)
private def box27686_25_gram741_run32 : Option (Grid 12) := box27686_25_gram741_run32Rows.map Grid.ofRows
private theorem box27686_25_gram741_run32_eq : (box27686_25_gram741_run0.bind (run row27686Orientation.signs 16 0x63a996b898b6a685987396738573769263527632857153718741862192a08270)) = box27686_25_gram741_run32 := by decide +kernel

private theorem box27686_25_gram741_run : box27686_25_gram739_right.bind (run row27686Orientation.signs 48 0x63a996b898b6a685987396738573769263527632857153718741862192a082703270a940974086b961a597a387a396a375a390a380a38493a983a2738273527381732173a0738073635275a19671a4718471a37163715371437187417031a621) = box27686_25_gram741_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63a996b898b6a685987396738573769263527632857153718741862192a082703270a940974086b961a597a387a396a375a390a380a38493a983a2738273527381732173a0738073635275a19671a4718471a37163715371437187417031a621 box27686_25_gram741_run0_eq (box27686_25_gram741_run32_eq)

def box27686_25_gram741 : Tree 12 := .close 48 0x63a996b898b6a685987396738573769263527632857153718741862192a082703270a940974086b961a597a387a396a375a390a380a38493a983a2738273527381732173a0738073635275a19671a4718471a37163715371437187417031a621
private theorem box27686_25_gram741_checked : box27686_25_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram739_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram741_run (by decide +kernel)

def box27686_25_gram739 : Tree 12 := .split 45 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a675765376326352a9409873a27352732173a073a653635284715371a34140313270974097a387a375a390a38493a9835273a0739143a3715371437170313270 1 7 (-89510335018366) box27686_25_gram740 box27686_25_gram741
private theorem box27686_25_gram739_checked : box27686_25_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram738_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram739_run box27686_25_gram739_left_eq box27686_25_gram739_right_eq box27686_25_gram740_checked box27686_25_gram741_checked

private def box27686_25_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram738_right.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296b8862186b996b861a58273817396718741a621862161a59873827381737692635296718741a62192a0a9409740914061a592a390a3a273527381732173a653765363528471874140313270a94097a387a38493a9835273a0739143a37163715371437170313270))).map Grid.toRows)
private def box27686_25_gram742_run0 : Option (Grid 12) := box27686_25_gram742_run0Rows.map Grid.ofRows
private theorem box27686_25_gram742_run0_eq : (box27686_25_gram738_right.bind (run row27686Orientation.signs 32 0xa9659574a6939753956296b8862186b996b861a58273817396718741a621862161a59873827381737692635296718741a62192a0a9409740914061a592a390a3a273527381732173a653765363528471874140313270a94097a387a38493a9835273a0739143a37163715371437170313270)) = box27686_25_gram742_run0 := by decide +kernel

private def box27686_25_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram742_run0.bind (run row27686Orientation.signs 25 0xa9659574a6939753956296b8862186b996b861a58273817396718741a621862161a59873827381737692635296718741a621))).map Grid.toRows)
private def box27686_25_gram742_run32 : Option (Grid 12) := box27686_25_gram742_run32Rows.map Grid.ofRows
private theorem box27686_25_gram742_run32_eq : (box27686_25_gram742_run0.bind (run row27686Orientation.signs 25 0xa9659574a6939753956296b8862186b996b861a58273817396718741a621862161a59873827381737692635296718741a621)) = box27686_25_gram742_run32 := by decide +kernel

private theorem box27686_25_gram742_run : box27686_25_gram738_right.bind (run row27686Orientation.signs 57 0xa9659574a6939753956296b8862186b996b861a58273817396718741a621862161a59873827381737692635296718741a62192a0a9409740914061a592a390a3a273527381732173a653765363528471874140313270a94097a387a38493a9835273a0739143a37163715371437170313270) = box27686_25_gram742_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa9659574a6939753956296b8862186b996b861a58273817396718741a621862161a59873827381737692635296718741a62192a0a9409740914061a592a390a3a273527381732173a653765363528471874140313270a94097a387a38493a9835273a0739143a37163715371437170313270 box27686_25_gram742_run0_eq (box27686_25_gram742_run32_eq)

def box27686_25_gram742 : Tree 12 := .close 57 0xa9659574a6939753956296b8862186b996b861a58273817396718741a621862161a59873827381737692635296718741a62192a0a9409740914061a592a390a3a273527381732173a653765363528471874140313270a94097a387a38493a9835273a0739143a37163715371437170313270
private theorem box27686_25_gram742_checked : box27686_25_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram738_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram742_run (by decide +kernel)

def box27686_25_gram738 : Tree 12 := .split 25 0x984090a3849398408493a98380738471a9409840632087a3849360528471a051a34184a752738073507387a175a154a1a471 3 7 (1974459048816) box27686_25_gram739 box27686_25_gram742
private theorem box27686_25_gram738_checked : box27686_25_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram734_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram738_run box27686_25_gram738_left_eq box27686_25_gram738_right_eq box27686_25_gram739_checked box27686_25_gram742_checked

def box27686_25_gram734 : Tree 12 := .split 13 0x985395435471537175a385734031327087a3a371537143717031 1 10 (129175673960916) box27686_25_gram735 box27686_25_gram738
private theorem box27686_25_gram734_checked : box27686_25_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram733_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram734_run box27686_25_gram734_left_eq box27686_25_gram734_right_eq box27686_25_gram735_checked box27686_25_gram738_checked

private def box27686_25_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram733_right.bind (run row27686Orientation.signs 4 0x6372327043717031))).map Grid.toRows)
private def box27686_25_gram743_run0 : Option (Grid 12) := box27686_25_gram743_run0Rows.map Grid.ofRows
private theorem box27686_25_gram743_run0_eq : (box27686_25_gram733_right.bind (run row27686Orientation.signs 4 0x6372327043717031)) = box27686_25_gram743_run0 := by decide +kernel

private theorem box27686_25_gram743_run : box27686_25_gram733_right.bind (run row27686Orientation.signs 4 0x6372327043717031) = box27686_25_gram743_run0 :=
  box27686_25_gram743_run0_eq

private def box27686_25_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram743_run0 0 0 1 10 (129175673960916) false).map Grid.toRows)
private def box27686_25_gram743_left : Option (Grid 12) := box27686_25_gram743_leftRows.map Grid.ofRows
private theorem box27686_25_gram743_left_eq : splitChild? row27686Orientation.signs box27686_25_gram743_run0 0 0 1 10 (129175673960916) false = box27686_25_gram743_left := by decide +kernel

private def box27686_25_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram743_run0 0 0 1 10 (129175673960916) true).map Grid.toRows)
private def box27686_25_gram743_right : Option (Grid 12) := box27686_25_gram743_rightRows.map Grid.ofRows
private theorem box27686_25_gram743_right_eq : splitChild? row27686Orientation.signs box27686_25_gram743_run0 0 0 1 10 (129175673960916) true = box27686_25_gram743_right := by decide +kernel

private def box27686_25_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram743_left.bind (run row27686Orientation.signs 20 0x9840217387a13210849381732173984032102173807384715471537184a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram744_run0 : Option (Grid 12) := box27686_25_gram744_run0Rows.map Grid.ofRows
private theorem box27686_25_gram744_run0_eq : (box27686_25_gram743_left.bind (run row27686Orientation.signs 20 0x9840217387a13210849381732173984032102173807384715471537184a787a387a175a1a471a371)) = box27686_25_gram744_run0 := by decide +kernel

private theorem box27686_25_gram744_run : box27686_25_gram743_left.bind (run row27686Orientation.signs 20 0x9840217387a13210849381732173984032102173807384715471537184a787a387a175a1a471a371) = box27686_25_gram744_run0 :=
  box27686_25_gram744_run0_eq

private def box27686_25_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram744_run0 0 0 3 7 (1974459048816) false).map Grid.toRows)
private def box27686_25_gram744_left : Option (Grid 12) := box27686_25_gram744_leftRows.map Grid.ofRows
private theorem box27686_25_gram744_left_eq : splitChild? row27686Orientation.signs box27686_25_gram744_run0 0 0 3 7 (1974459048816) false = box27686_25_gram744_left := by decide +kernel

private def box27686_25_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram744_run0 0 0 3 7 (1974459048816) true).map Grid.toRows)
private def box27686_25_gram744_right : Option (Grid 12) := box27686_25_gram744_rightRows.map Grid.ofRows
private theorem box27686_25_gram744_right_eq : splitChild? row27686Orientation.signs box27686_25_gram744_run0 0 0 3 7 (1974459048816) true = box27686_25_gram744_right := by decide +kernel

private def box27686_25_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram744_left.bind (run row27686Orientation.signs 32 0xa9659574a693975395626352967196b8a67575a392a38621a9409840321061a59783a27382735273817321738073a6537653635287a18471637197314031321087a38493a983527381732173a0739143a3715371437170313210))).map Grid.toRows)
private def box27686_25_gram745_run0 : Option (Grid 12) := box27686_25_gram745_run0Rows.map Grid.ofRows
private theorem box27686_25_gram745_run0_eq : (box27686_25_gram744_left.bind (run row27686Orientation.signs 32 0xa9659574a693975395626352967196b8a67575a392a38621a9409840321061a59783a27382735273817321738073a6537653635287a18471637197314031321087a38493a983527381732173a0739143a3715371437170313210)) = box27686_25_gram745_run0 := by decide +kernel

private def box27686_25_gram745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram745_run0.bind (run row27686Orientation.signs 13 0xa9659574a693975395626352967196b8a67575a392a38621a940))).map Grid.toRows)
private def box27686_25_gram745_run32 : Option (Grid 12) := box27686_25_gram745_run32Rows.map Grid.ofRows
private theorem box27686_25_gram745_run32_eq : (box27686_25_gram745_run0.bind (run row27686Orientation.signs 13 0xa9659574a693975395626352967196b8a67575a392a38621a940)) = box27686_25_gram745_run32 := by decide +kernel

private theorem box27686_25_gram745_run : box27686_25_gram744_left.bind (run row27686Orientation.signs 45 0xa9659574a693975395626352967196b8a67575a392a38621a9409840321061a59783a27382735273817321738073a6537653635287a18471637197314031321087a38493a983527381732173a0739143a3715371437170313210) = box27686_25_gram745_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa9659574a693975395626352967196b8a67575a392a38621a9409840321061a59783a27382735273817321738073a6537653635287a18471637197314031321087a38493a983527381732173a0739143a3715371437170313210 box27686_25_gram745_run0_eq (box27686_25_gram745_run32_eq)

def box27686_25_gram745 : Tree 12 := .close 45 0xa9659574a693975395626352967196b8a67575a392a38621a9409840321061a59783a27382735273817321738073a6537653635287a18471637197314031321087a38493a983527381732173a0739143a3715371437170313210
private theorem box27686_25_gram745_checked : box27686_25_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram744_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram745_run (by decide +kernel)

private def box27686_25_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram744_right.bind (run row27686Orientation.signs 32 0x9754549397539562967196b861a592a3a2735273a6218621a94098409140321061a590a3a2738273817321738073a6537653635284718741973140313270a94087a38493a983978352738173a0739143a371437170313210))).map Grid.toRows)
private def box27686_25_gram746_run0 : Option (Grid 12) := box27686_25_gram746_run0Rows.map Grid.ofRows
private theorem box27686_25_gram746_run0_eq : (box27686_25_gram744_right.bind (run row27686Orientation.signs 32 0x9754549397539562967196b861a592a3a2735273a6218621a94098409140321061a590a3a2738273817321738073a6537653635284718741973140313270a94087a38493a983978352738173a0739143a371437170313210)) = box27686_25_gram746_run0 := by decide +kernel

private def box27686_25_gram746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram746_run0.bind (run row27686Orientation.signs 12 0x9754549397539562967196b861a592a3a2735273a6218621))).map Grid.toRows)
private def box27686_25_gram746_run32 : Option (Grid 12) := box27686_25_gram746_run32Rows.map Grid.ofRows
private theorem box27686_25_gram746_run32_eq : (box27686_25_gram746_run0.bind (run row27686Orientation.signs 12 0x9754549397539562967196b861a592a3a2735273a6218621)) = box27686_25_gram746_run32 := by decide +kernel

private theorem box27686_25_gram746_run : box27686_25_gram744_right.bind (run row27686Orientation.signs 44 0x9754549397539562967196b861a592a3a2735273a6218621a94098409140321061a590a3a2738273817321738073a6537653635284718741973140313270a94087a38493a983978352738173a0739143a371437170313210) = box27686_25_gram746_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x9754549397539562967196b861a592a3a2735273a6218621a94098409140321061a590a3a2738273817321738073a6537653635284718741973140313270a94087a38493a983978352738173a0739143a371437170313210 box27686_25_gram746_run0_eq (box27686_25_gram746_run32_eq)

def box27686_25_gram746 : Tree 12 := .close 44 0x9754549397539562967196b861a592a3a2735273a6218621a94098409140321061a590a3a2738273817321738073a6537653635284718741973140313270a94087a38493a983978352738173a0739143a371437170313210
private theorem box27686_25_gram746_checked : box27686_25_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram744_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram746_run (by decide +kernel)

def box27686_25_gram744 : Tree 12 := .split 20 0x9840217387a13210849381732173984032102173807384715471537184a787a387a175a1a471a371 3 7 (1974459048816) box27686_25_gram745 box27686_25_gram746
private theorem box27686_25_gram744_checked : box27686_25_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram743_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram744_run box27686_25_gram744_left_eq box27686_25_gram744_right_eq box27686_25_gram745_checked box27686_25_gram746_checked

private def box27686_25_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram743_right.bind (run row27686Orientation.signs 12 0x53717051503175a35073537184a787a387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram747_run0 : Option (Grid 12) := box27686_25_gram747_run0Rows.map Grid.ofRows
private theorem box27686_25_gram747_run0_eq : (box27686_25_gram743_right.bind (run row27686Orientation.signs 12 0x53717051503175a35073537184a787a387a175a1a471a371)) = box27686_25_gram747_run0 := by decide +kernel

private theorem box27686_25_gram747_run : box27686_25_gram743_right.bind (run row27686Orientation.signs 12 0x53717051503175a35073537184a787a387a175a1a471a371) = box27686_25_gram747_run0 :=
  box27686_25_gram747_run0_eq

private def box27686_25_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram747_run0 0 0 3 7 (1974459048816) false).map Grid.toRows)
private def box27686_25_gram747_left : Option (Grid 12) := box27686_25_gram747_leftRows.map Grid.ofRows
private theorem box27686_25_gram747_left_eq : splitChild? row27686Orientation.signs box27686_25_gram747_run0 0 0 3 7 (1974459048816) false = box27686_25_gram747_left := by decide +kernel

private def box27686_25_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram747_run0 0 0 3 7 (1974459048816) true).map Grid.toRows)
private def box27686_25_gram747_right : Option (Grid 12) := box27686_25_gram747_rightRows.map Grid.ofRows
private theorem box27686_25_gram747_right_eq : splitChild? row27686Orientation.signs box27686_25_gram747_run0 0 0 3 7 (1974459048816) true = box27686_25_gram747_right := by decide +kernel

private def box27686_25_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram747_left.bind (run row27686Orientation.signs 32 0x61a5a273527321737632a621321061a5a2732173a621321061a5a273217398409140321090a321736352a62132108493a273527381732173a9409840321061a52173a0738073a65376536352847153714031321087a375a3527321739143a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram748_run0 : Option (Grid 12) := box27686_25_gram748_run0Rows.map Grid.ofRows
private theorem box27686_25_gram748_run0_eq : (box27686_25_gram747_left.bind (run row27686Orientation.signs 32 0x61a5a273527321737632a621321061a5a2732173a621321061a5a273217398409140321090a321736352a62132108493a273527381732173a9409840321061a52173a0738073a65376536352847153714031321087a375a3527321739143a3715371437170313270)) = box27686_25_gram748_run0 := by decide +kernel

private def box27686_25_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram748_run0.bind (run row27686Orientation.signs 20 0x61a5a273527321737632a621321061a5a2732173a621321061a5a273217398409140321090a32173))).map Grid.toRows)
private def box27686_25_gram748_run32 : Option (Grid 12) := box27686_25_gram748_run32Rows.map Grid.ofRows
private theorem box27686_25_gram748_run32_eq : (box27686_25_gram748_run0.bind (run row27686Orientation.signs 20 0x61a5a273527321737632a621321061a5a2732173a621321061a5a273217398409140321090a32173)) = box27686_25_gram748_run32 := by decide +kernel

private theorem box27686_25_gram748_run : box27686_25_gram747_left.bind (run row27686Orientation.signs 52 0x61a5a273527321737632a621321061a5a2732173a621321061a5a273217398409140321090a321736352a62132108493a273527381732173a9409840321061a52173a0738073a65376536352847153714031321087a375a3527321739143a3715371437170313270) = box27686_25_gram748_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x61a5a273527321737632a621321061a5a2732173a621321061a5a273217398409140321090a321736352a62132108493a273527381732173a9409840321061a52173a0738073a65376536352847153714031321087a375a3527321739143a3715371437170313270 box27686_25_gram748_run0_eq (box27686_25_gram748_run32_eq)

private def box27686_25_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram748_run32 0 0 1 7 (-78169362169768) false).map Grid.toRows)
private def box27686_25_gram748_left : Option (Grid 12) := box27686_25_gram748_leftRows.map Grid.ofRows
private theorem box27686_25_gram748_left_eq : splitChild? row27686Orientation.signs box27686_25_gram748_run32 0 0 1 7 (-78169362169768) false = box27686_25_gram748_left := by decide +kernel

private def box27686_25_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram748_run32 0 0 1 7 (-78169362169768) true).map Grid.toRows)
private def box27686_25_gram748_right : Option (Grid 12) := box27686_25_gram748_rightRows.map Grid.ofRows
private theorem box27686_25_gram748_right_eq : splitChild? row27686Orientation.signs box27686_25_gram748_run32 0 0 1 7 (-78169362169768) true = box27686_25_gram748_right := by decide +kernel

private def box27686_25_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram748_left.bind (run row27686Orientation.signs 30 0x529696a592a3a6935273954395626352967154715371762192a03270a940974075a392a390a3a98352732173a07375a1a471a3715371437197317031))).map Grid.toRows)
private def box27686_25_gram749_run0 : Option (Grid 12) := box27686_25_gram749_run0Rows.map Grid.ofRows
private theorem box27686_25_gram749_run0_eq : (box27686_25_gram748_left.bind (run row27686Orientation.signs 30 0x529696a592a3a6935273954395626352967154715371762192a03270a940974075a392a390a3a98352732173a07375a1a471a3715371437197317031)) = box27686_25_gram749_run0 := by decide +kernel

private theorem box27686_25_gram749_run : box27686_25_gram748_left.bind (run row27686Orientation.signs 30 0x529696a592a3a6935273954395626352967154715371762192a03270a940974075a392a390a3a98352732173a07375a1a471a3715371437197317031) = box27686_25_gram749_run0 :=
  box27686_25_gram749_run0_eq

def box27686_25_gram749 : Tree 12 := .close 30 0x529696a592a3a6935273954395626352967154715371762192a03270a940974075a392a390a3a98352732173a07375a1a471a3715371437197317031
private theorem box27686_25_gram749_checked : box27686_25_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram748_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram749_run (by decide +kernel)

private def box27686_25_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram748_right.bind (run row27686Orientation.signs 32 0x9560961060a996b898b696a561a5a67575a390a3a6939873a0739543956296526352605276329671547153717051973150318621a940321086b961a5957487a375a392a390a3a983a2738273527381732173a073507395439143635287a175a19671a4715471a3715371437197317031a62176213210))).map Grid.toRows)
private def box27686_25_gram750_run0 : Option (Grid 12) := box27686_25_gram750_run0Rows.map Grid.ofRows
private theorem box27686_25_gram750_run0_eq : (box27686_25_gram748_right.bind (run row27686Orientation.signs 32 0x9560961060a996b898b696a561a5a67575a390a3a6939873a0739543956296526352605276329671547153717051973150318621a940321086b961a5957487a375a392a390a3a983a2738273527381732173a073507395439143635287a175a19671a4715471a3715371437197317031a62176213210)) = box27686_25_gram750_run0 := by decide +kernel

private def box27686_25_gram750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram750_run0.bind (run row27686Orientation.signs 27 0x9560961060a996b898b696a561a5a67575a390a3a6939873a0739543956296526352605276329671547153717051973150318621a940))).map Grid.toRows)
private def box27686_25_gram750_run32 : Option (Grid 12) := box27686_25_gram750_run32Rows.map Grid.ofRows
private theorem box27686_25_gram750_run32_eq : (box27686_25_gram750_run0.bind (run row27686Orientation.signs 27 0x9560961060a996b898b696a561a5a67575a390a3a6939873a0739543956296526352605276329671547153717051973150318621a940)) = box27686_25_gram750_run32 := by decide +kernel

private theorem box27686_25_gram750_run : box27686_25_gram748_right.bind (run row27686Orientation.signs 59 0x9560961060a996b898b696a561a5a67575a390a3a6939873a0739543956296526352605276329671547153717051973150318621a940321086b961a5957487a375a392a390a3a983a2738273527381732173a073507395439143635287a175a19671a4715471a3715371437197317031a62176213210) = box27686_25_gram750_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x9560961060a996b898b696a561a5a67575a390a3a6939873a0739543956296526352605276329671547153717051973150318621a940321086b961a5957487a375a392a390a3a983a2738273527381732173a073507395439143635287a175a19671a4715471a3715371437197317031a62176213210 box27686_25_gram750_run0_eq (box27686_25_gram750_run32_eq)

def box27686_25_gram750 : Tree 12 := .close 59 0x9560961060a996b898b696a561a5a67575a390a3a6939873a0739543956296526352605276329671547153717051973150318621a940321086b961a5957487a375a392a390a3a983a2738273527381732173a073507395439143635287a175a19671a4715471a3715371437197317031a62176213210
private theorem box27686_25_gram750_checked : box27686_25_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram748_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram750_run (by decide +kernel)

def box27686_25_gram748 : Tree 12 := .split 52 0x61a5a273527321737632a621321061a5a2732173a621321061a5a273217398409140321090a321736352a62132108493a273527381732173a9409840321061a52173a0738073a65376536352847153714031321087a375a3527321739143a3715371437170313270 1 7 (-78169362169768) box27686_25_gram749 box27686_25_gram750
private theorem box27686_25_gram748_checked : box27686_25_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram747_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram748_run box27686_25_gram748_left_eq box27686_25_gram748_right_eq box27686_25_gram749_checked box27686_25_gram750_checked

private def box27686_25_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram747_right.bind (run row27686Orientation.signs 32 0x61a5a273217363527632a621321061a5a2732173a621321061a5a27321736352a621321061a5a27352732173a6213210a273217398409140321061a575a390a38493a9838173a940984021738073a6537653635284714031327087a35273a0739143a371437170313270))).map Grid.toRows)
private def box27686_25_gram751_run0 : Option (Grid 12) := box27686_25_gram751_run0Rows.map Grid.ofRows
private theorem box27686_25_gram751_run0_eq : (box27686_25_gram747_right.bind (run row27686Orientation.signs 32 0x61a5a273217363527632a621321061a5a2732173a621321061a5a27321736352a621321061a5a27352732173a6213210a273217398409140321061a575a390a38493a9838173a940984021738073a6537653635284714031327087a35273a0739143a371437170313270)) = box27686_25_gram751_run0 := by decide +kernel

private def box27686_25_gram751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram751_run0.bind (run row27686Orientation.signs 21 0x61a5a273217363527632a621321061a5a2732173a621321061a5a27321736352a621321061a5a2735273))).map Grid.toRows)
private def box27686_25_gram751_run32 : Option (Grid 12) := box27686_25_gram751_run32Rows.map Grid.ofRows
private theorem box27686_25_gram751_run32_eq : (box27686_25_gram751_run0.bind (run row27686Orientation.signs 21 0x61a5a273217363527632a621321061a5a2732173a621321061a5a27321736352a621321061a5a2735273)) = box27686_25_gram751_run32 := by decide +kernel

private theorem box27686_25_gram751_run : box27686_25_gram747_right.bind (run row27686Orientation.signs 53 0x61a5a273217363527632a621321061a5a2732173a621321061a5a27321736352a621321061a5a27352732173a6213210a273217398409140321061a575a390a38493a9838173a940984021738073a6537653635284714031327087a35273a0739143a371437170313270) = box27686_25_gram751_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x61a5a273217363527632a621321061a5a2732173a621321061a5a27321736352a621321061a5a27352732173a6213210a273217398409140321061a575a390a38493a9838173a940984021738073a6537653635284714031327087a35273a0739143a371437170313270 box27686_25_gram751_run0_eq (box27686_25_gram751_run32_eq)

private def box27686_25_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram751_run32 0 0 1 7 (-78169362169768) false).map Grid.toRows)
private def box27686_25_gram751_left : Option (Grid 12) := box27686_25_gram751_leftRows.map Grid.ofRows
private theorem box27686_25_gram751_left_eq : splitChild? row27686Orientation.signs box27686_25_gram751_run32 0 0 1 7 (-78169362169768) false = box27686_25_gram751_left := by decide +kernel

private def box27686_25_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram751_run32 0 0 1 7 (-78169362169768) true).map Grid.toRows)
private def box27686_25_gram751_right : Option (Grid 12) := box27686_25_gram751_rightRows.map Grid.ofRows
private theorem box27686_25_gram751_right_eq : splitChild? row27686Orientation.signs box27686_25_gram751_run32 0 0 1 7 (-78169362169768) true = box27686_25_gram751_right := by decide +kernel

private def box27686_25_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram751_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873635296718621762182703270974086b982a761a587a390a380a3a9839873527381732173a0738073914375a182a19671a37153714371974197317031a6217621))).map Grid.toRows)
private def box27686_25_gram752_run0 : Option (Grid 12) := box27686_25_gram752_run0Rows.map Grid.ofRows
private theorem box27686_25_gram752_run0_eq : (box27686_25_gram751_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873635296718621762182703270974086b982a761a587a390a380a3a9839873527381732173a0738073914375a182a19671a37153714371974197317031a6217621)) = box27686_25_gram752_run0 := by decide +kernel

private def box27686_25_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram752_run0.bind (run row27686Orientation.signs 4 0x63b8b39898b69873))).map Grid.toRows)
private def box27686_25_gram752_run32 : Option (Grid 12) := box27686_25_gram752_run32Rows.map Grid.ofRows
private theorem box27686_25_gram752_run32_eq : (box27686_25_gram752_run0.bind (run row27686Orientation.signs 4 0x63b8b39898b69873)) = box27686_25_gram752_run32 := by decide +kernel

private theorem box27686_25_gram752_run : box27686_25_gram751_left.bind (run row27686Orientation.signs 36 0x63b8b39898b69873635296718621762182703270974086b982a761a587a390a380a3a9839873527381732173a0738073914375a182a19671a37153714371974197317031a6217621) = box27686_25_gram752_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b8b39898b69873635296718621762182703270974086b982a761a587a390a380a3a9839873527381732173a0738073914375a182a19671a37153714371974197317031a6217621 box27686_25_gram752_run0_eq (box27686_25_gram752_run32_eq)

def box27686_25_gram752 : Tree 12 := .close 36 0x63b8b39898b69873635296718621762182703270974086b982a761a587a390a380a3a9839873527381732173a0738073914375a182a19671a37153714371974197317031a6217621
private theorem box27686_25_gram752_checked : box27686_25_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram751_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram752_run (by decide +kernel)

private def box27686_25_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram751_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987363529671537197318621762132709740914086b961a587a375a390a3a98398738273527381732173a0739143763287a175a19671a3715371437197317031a62176213210))).map Grid.toRows)
private def box27686_25_gram753_run0 : Option (Grid 12) := box27686_25_gram753_run0Rows.map Grid.ofRows
private theorem box27686_25_gram753_run0_eq : (box27686_25_gram751_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987363529671537197318621762132709740914086b961a587a375a390a3a98398738273527381732173a0739143763287a175a19671a3715371437197317031a62176213210)) = box27686_25_gram753_run0 := by decide +kernel

private def box27686_25_gram753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram753_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6987363529671))).map Grid.toRows)
private def box27686_25_gram753_run32 : Option (Grid 12) := box27686_25_gram753_run32Rows.map Grid.ofRows
private theorem box27686_25_gram753_run32_eq : (box27686_25_gram753_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6987363529671)) = box27686_25_gram753_run32 := by decide +kernel

private theorem box27686_25_gram753_run : box27686_25_gram751_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b6987363529671537197318621762132709740914086b961a587a375a390a3a98398738273527381732173a0739143763287a175a19671a3715371437197317031a62176213210) = box27686_25_gram753_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6987363529671537197318621762132709740914086b961a587a375a390a3a98398738273527381732173a0739143763287a175a19671a3715371437197317031a62176213210 box27686_25_gram753_run0_eq (box27686_25_gram753_run32_eq)

def box27686_25_gram753 : Tree 12 := .close 39 0x63b996b8b39898b6987363529671537197318621762132709740914086b961a587a375a390a3a98398738273527381732173a0739143763287a175a19671a3715371437197317031a62176213210
private theorem box27686_25_gram753_checked : box27686_25_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram751_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram753_run (by decide +kernel)

def box27686_25_gram751 : Tree 12 := .split 53 0x61a5a273217363527632a621321061a5a2732173a621321061a5a27321736352a621321061a5a27352732173a6213210a273217398409140321061a575a390a38493a9838173a940984021738073a6537653635284714031327087a35273a0739143a371437170313270 1 7 (-78169362169768) box27686_25_gram752 box27686_25_gram753
private theorem box27686_25_gram751_checked : box27686_25_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram747_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram751_run box27686_25_gram751_left_eq box27686_25_gram751_right_eq box27686_25_gram752_checked box27686_25_gram753_checked

def box27686_25_gram747 : Tree 12 := .split 12 0x53717051503175a35073537184a787a387a175a1a471a371 3 7 (1974459048816) box27686_25_gram748 box27686_25_gram751
private theorem box27686_25_gram747_checked : box27686_25_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram743_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram747_run box27686_25_gram747_left_eq box27686_25_gram747_right_eq box27686_25_gram748_checked box27686_25_gram751_checked

def box27686_25_gram743 : Tree 12 := .split 4 0x6372327043717031 1 10 (129175673960916) box27686_25_gram744 box27686_25_gram747
private theorem box27686_25_gram743_checked : box27686_25_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram733_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram743_run box27686_25_gram743_left_eq box27686_25_gram743_right_eq box27686_25_gram744_checked box27686_25_gram747_checked

def box27686_25_gram733 : Tree 12 := .split 0 0x0 1 7 (-83839848594067) box27686_25_gram734 box27686_25_gram743
theorem box27686_25_gram733_checked : box27686_25_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram732_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram733_run box27686_25_gram733_left_eq box27686_25_gram733_right_eq box27686_25_gram734_checked box27686_25_gram743_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
