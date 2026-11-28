module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram2574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2573_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_27_gram2574_run0 : Option (Grid 12) := box27686_27_gram2574_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2574_run0_eq : (box27686_27_gram2573_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_27_gram2574_run0 := by decide +kernel

private theorem box27686_27_gram2574_run : box27686_27_gram2573_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_27_gram2574_run0 :=
  box27686_27_gram2574_run0_eq

private def box27686_27_gram2574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2574_run0 0 0 3 7 (102968586979595) false).map Grid.toRows)
private def box27686_27_gram2574_left : Option (Grid 12) := box27686_27_gram2574_leftRows.map Grid.ofRows
private theorem box27686_27_gram2574_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2574_run0 0 0 3 7 (102968586979595) false = box27686_27_gram2574_left := by decide +kernel

private def box27686_27_gram2574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2574_run0 0 0 3 7 (102968586979595) true).map Grid.toRows)
private def box27686_27_gram2574_right : Option (Grid 12) := box27686_27_gram2574_rightRows.map Grid.ofRows
private theorem box27686_27_gram2574_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2574_run0 0 0 3 7 (102968586979595) true = box27686_27_gram2574_right := by decide +kernel

private def box27686_27_gram2575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2574_left.bind (run row27686Orientation.signs 3 0x954154314371))).map Grid.toRows)
private def box27686_27_gram2575_run0 : Option (Grid 12) := box27686_27_gram2575_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2575_run0_eq : (box27686_27_gram2574_left.bind (run row27686Orientation.signs 3 0x954154314371)) = box27686_27_gram2575_run0 := by decide +kernel

private theorem box27686_27_gram2575_run : box27686_27_gram2574_left.bind (run row27686Orientation.signs 3 0x954154314371) = box27686_27_gram2575_run0 :=
  box27686_27_gram2575_run0_eq

private def box27686_27_gram2575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2575_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2575_left : Option (Grid 12) := box27686_27_gram2575_leftRows.map Grid.ofRows
private theorem box27686_27_gram2575_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2575_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2575_left := by decide +kernel

private def box27686_27_gram2575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2575_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2575_right : Option (Grid 12) := box27686_27_gram2575_rightRows.map Grid.ofRows
private theorem box27686_27_gram2575_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2575_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2575_right := by decide +kernel

private def box27686_27_gram2576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2575_left.bind (run row27686Orientation.signs 2 0x50737051))).map Grid.toRows)
private def box27686_27_gram2576_run0 : Option (Grid 12) := box27686_27_gram2576_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2576_run0_eq : (box27686_27_gram2575_left.bind (run row27686Orientation.signs 2 0x50737051)) = box27686_27_gram2576_run0 := by decide +kernel

private theorem box27686_27_gram2576_run : box27686_27_gram2575_left.bind (run row27686Orientation.signs 2 0x50737051) = box27686_27_gram2576_run0 :=
  box27686_27_gram2576_run0_eq

private def box27686_27_gram2576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2576_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2576_left : Option (Grid 12) := box27686_27_gram2576_leftRows.map Grid.ofRows
private theorem box27686_27_gram2576_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2576_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2576_left := by decide +kernel

private def box27686_27_gram2576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2576_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2576_right : Option (Grid 12) := box27686_27_gram2576_rightRows.map Grid.ofRows
private theorem box27686_27_gram2576_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2576_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2576_right := by decide +kernel

private def box27686_27_gram2577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2576_left.bind (run row27686Orientation.signs 32 0x7653804384a0804384a0804384a09753804363724351a051503184a0327054715371a0517051403184a743a787a3a0738073507375a1a471a3713271765175317031))).map Grid.toRows)
private def box27686_27_gram2577_run0 : Option (Grid 12) := box27686_27_gram2577_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2577_run0_eq : (box27686_27_gram2576_left.bind (run row27686Orientation.signs 32 0x7653804384a0804384a0804384a09753804363724351a051503184a0327054715371a0517051403184a743a787a3a0738073507375a1a471a3713271765175317031)) = box27686_27_gram2577_run0 := by decide +kernel

private def box27686_27_gram2577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2577_run0.bind (run row27686Orientation.signs 1 0x7653))).map Grid.toRows)
private def box27686_27_gram2577_run32 : Option (Grid 12) := box27686_27_gram2577_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2577_run32_eq : (box27686_27_gram2577_run0.bind (run row27686Orientation.signs 1 0x7653)) = box27686_27_gram2577_run32 := by decide +kernel

private theorem box27686_27_gram2577_run : box27686_27_gram2576_left.bind (run row27686Orientation.signs 33 0x7653804384a0804384a0804384a09753804363724351a051503184a0327054715371a0517051403184a743a787a3a0738073507375a1a471a3713271765175317031) = box27686_27_gram2577_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x7653804384a0804384a0804384a09753804363724351a051503184a0327054715371a0517051403184a743a787a3a0738073507375a1a471a3713271765175317031 box27686_27_gram2577_run0_eq (box27686_27_gram2577_run32_eq)

private def box27686_27_gram2577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2577_run32 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram2577_left : Option (Grid 12) := box27686_27_gram2577_leftRows.map Grid.ofRows
private theorem box27686_27_gram2577_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2577_run32 0 0 3 7 (97080175932041) false = box27686_27_gram2577_left := by decide +kernel

private def box27686_27_gram2577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2577_run32 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram2577_right : Option (Grid 12) := box27686_27_gram2577_rightRows.map Grid.ofRows
private theorem box27686_27_gram2577_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2577_run32 0 0 3 7 (97080175932041) true = box27686_27_gram2577_right := by decide +kernel

private def box27686_27_gram2578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2577_left.bind (run row27686Orientation.signs 32 0x98b696758621762186b996b89675617598438621762184a082a061a5807376536352a62197402130819352739543914361529571a27140313270213043a787a3a273527391436372a3715371703132709840))).map Grid.toRows)
private def box27686_27_gram2578_run0 : Option (Grid 12) := box27686_27_gram2578_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2578_run0_eq : (box27686_27_gram2577_left.bind (run row27686Orientation.signs 32 0x98b696758621762186b996b89675617598438621762184a082a061a5807376536352a62197402130819352739543914361529571a27140313270213043a787a3a273527391436372a3715371703132709840)) = box27686_27_gram2578_run0 := by decide +kernel

private def box27686_27_gram2578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2578_run0.bind (run row27686Orientation.signs 9 0x98b696758621762186b996b8967561759843))).map Grid.toRows)
private def box27686_27_gram2578_run32 : Option (Grid 12) := box27686_27_gram2578_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2578_run32_eq : (box27686_27_gram2578_run0.bind (run row27686Orientation.signs 9 0x98b696758621762186b996b8967561759843)) = box27686_27_gram2578_run32 := by decide +kernel

private theorem box27686_27_gram2578_run : box27686_27_gram2577_left.bind (run row27686Orientation.signs 41 0x98b696758621762186b996b89675617598438621762184a082a061a5807376536352a62197402130819352739543914361529571a27140313270213043a787a3a273527391436372a3715371703132709840) = box27686_27_gram2578_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b696758621762186b996b89675617598438621762184a082a061a5807376536352a62197402130819352739543914361529571a27140313270213043a787a3a273527391436372a3715371703132709840 box27686_27_gram2578_run0_eq (box27686_27_gram2578_run32_eq)

def box27686_27_gram2578 : Tree 12 := .close 41 0x98b696758621762186b996b89675617598438621762184a082a061a5807376536352a62197402130819352739543914361529571a27140313270213043a787a3a273527391436372a3715371703132709840
private theorem box27686_27_gram2578_checked : box27686_27_gram2578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2577_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2578_run (by decide +kernel)

private def box27686_27_gram2579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2577_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a7617581938073914361527632a271a451a3515431403187a0327098402130632043a76075a2735273a07380737653a3716371537132717531703187a0))).map Grid.toRows)
private def box27686_27_gram2579_run0 : Option (Grid 12) := box27686_27_gram2579_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2579_run0_eq : (box27686_27_gram2577_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a7617581938073914361527632a271a451a3515431403187a0327098402130632043a76075a2735273a07380737653a3716371537132717531703187a0)) = box27686_27_gram2579_run0 := by decide +kernel

private def box27686_27_gram2579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2579_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967563759843954395718621762184a082a09740))).map Grid.toRows)
private def box27686_27_gram2579_run32 : Option (Grid 12) := box27686_27_gram2579_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2579_run32_eq : (box27686_27_gram2579_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967563759843954395718621762184a082a09740)) = box27686_27_gram2579_run32 := by decide +kernel

private theorem box27686_27_gram2579_run : box27686_27_gram2577_right.bind (run row27686Orientation.signs 46 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a7617581938073914361527632a271a451a3515431403187a0327098402130632043a76075a2735273a07380737653a3716371537132717531703187a0) = box27686_27_gram2579_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a7617581938073914361527632a271a451a3515431403187a0327098402130632043a76075a2735273a07380737653a3716371537132717531703187a0 box27686_27_gram2579_run0_eq (box27686_27_gram2579_run32_eq)

def box27686_27_gram2579 : Tree 12 := .close 46 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a7617581938073914361527632a271a451a3515431403187a0327098402130632043a76075a2735273a07380737653a3716371537132717531703187a0
private theorem box27686_27_gram2579_checked : box27686_27_gram2579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2577_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2579_run (by decide +kernel)

def box27686_27_gram2577 : Tree 12 := .split 33 0x7653804384a0804384a0804384a09753804363724351a051503184a0327054715371a0517051403184a743a787a3a0738073507375a1a471a3713271765175317031 3 7 (97080175932041) box27686_27_gram2578 box27686_27_gram2579
private theorem box27686_27_gram2577_checked : box27686_27_gram2577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2576_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2577_run box27686_27_gram2577_left_eq box27686_27_gram2577_right_eq box27686_27_gram2578_checked box27686_27_gram2579_checked

private def box27686_27_gram2580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2576_right.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371))).map Grid.toRows)
private def box27686_27_gram2580_run0 : Option (Grid 12) := box27686_27_gram2580_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2580_run0_eq : (box27686_27_gram2576_right.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371)) = box27686_27_gram2580_run0 := by decide +kernel

private theorem box27686_27_gram2580_run : box27686_27_gram2576_right.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371) = box27686_27_gram2580_run0 :=
  box27686_27_gram2580_run0_eq

private def box27686_27_gram2580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2580_run0 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram2580_left : Option (Grid 12) := box27686_27_gram2580_leftRows.map Grid.ofRows
private theorem box27686_27_gram2580_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2580_run0 0 0 3 7 (97080175932041) false = box27686_27_gram2580_left := by decide +kernel

private def box27686_27_gram2580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2580_run0 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram2580_right : Option (Grid 12) := box27686_27_gram2580_rightRows.map Grid.ofRows
private theorem box27686_27_gram2580_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2580_run0 0 0 3 7 (97080175932041) true = box27686_27_gram2580_right := by decide +kernel

private def box27686_27_gram2581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2580_left.bind (run row27686Orientation.signs 20 0x637276536372765363727653637298402173503184a0327032a787a3a07380739143a37153717031))).map Grid.toRows)
private def box27686_27_gram2581_run0 : Option (Grid 12) := box27686_27_gram2581_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2581_run0_eq : (box27686_27_gram2580_left.bind (run row27686Orientation.signs 20 0x637276536372765363727653637298402173503184a0327032a787a3a07380739143a37153717031)) = box27686_27_gram2581_run0 := by decide +kernel

private theorem box27686_27_gram2581_run : box27686_27_gram2580_left.bind (run row27686Orientation.signs 20 0x637276536372765363727653637298402173503184a0327032a787a3a07380739143a37153717031) = box27686_27_gram2581_run0 :=
  box27686_27_gram2581_run0_eq

private def box27686_27_gram2581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2581_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2581_left : Option (Grid 12) := box27686_27_gram2581_leftRows.map Grid.ofRows
private theorem box27686_27_gram2581_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2581_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2581_left := by decide +kernel

private def box27686_27_gram2581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2581_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2581_right : Option (Grid 12) := box27686_27_gram2581_rightRows.map Grid.ofRows
private theorem box27686_27_gram2581_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2581_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2581_right := by decide +kernel

private def box27686_27_gram2582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2581_left.bind (run row27686Orientation.signs 32 0x826186b996b8967586756175978385738273984387a185a19571974185418621762184a061a58193a653765395439143635295715371403121a043a79783a27382735273a073807375a154a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2582_run0 : Option (Grid 12) := box27686_27_gram2582_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2582_run0_eq : (box27686_27_gram2581_left.bind (run row27686Orientation.signs 32 0x826186b996b8967586756175978385738273984387a185a19571974185418621762184a061a58193a653765395439143635295715371403121a043a79783a27382735273a073807375a154a1a471a371a051)) = box27686_27_gram2582_run0 := by decide +kernel

private def box27686_27_gram2582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2582_run0.bind (run row27686Orientation.signs 9 0x826186b996b8967586756175978385738273))).map Grid.toRows)
private def box27686_27_gram2582_run32 : Option (Grid 12) := box27686_27_gram2582_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2582_run32_eq : (box27686_27_gram2582_run0.bind (run row27686Orientation.signs 9 0x826186b996b8967586756175978385738273)) = box27686_27_gram2582_run32 := by decide +kernel

private theorem box27686_27_gram2582_run : box27686_27_gram2581_left.bind (run row27686Orientation.signs 41 0x826186b996b8967586756175978385738273984387a185a19571974185418621762184a061a58193a653765395439143635295715371403121a043a79783a27382735273a073807375a154a1a471a371a051) = box27686_27_gram2582_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826186b996b8967586756175978385738273984387a185a19571974185418621762184a061a58193a653765395439143635295715371403121a043a79783a27382735273a073807375a154a1a471a371a051 box27686_27_gram2582_run0_eq (box27686_27_gram2582_run32_eq)

def box27686_27_gram2582 : Tree 12 := .close 41 0x826186b996b8967586756175978385738273984387a185a19571974185418621762184a061a58193a653765395439143635295715371403121a043a79783a27382735273a073807375a154a1a471a371a051
private theorem box27686_27_gram2582_checked : box27686_27_gram2582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2581_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2582_run (by decide +kernel)

private def box27686_27_gram2583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2581_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b896758675617582738073984387a185a1957197418621762184a061a5819385738073a65376539143635253714031213043a732a78273527375a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2583_run0 : Option (Grid 12) := box27686_27_gram2583_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2583_run0_eq : (box27686_27_gram2581_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b896758675617582738073984387a185a1957197418621762184a061a5819385738073a65376539143635253714031213043a732a78273527375a1a471a371a051)) = box27686_27_gram2583_run0 := by decide +kernel

private def box27686_27_gram2583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2583_run0.bind (run row27686Orientation.signs 7 0x6082607276816081826186b996b8))).map Grid.toRows)
private def box27686_27_gram2583_run32 : Option (Grid 12) := box27686_27_gram2583_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2583_run32_eq : (box27686_27_gram2583_run0.bind (run row27686Orientation.signs 7 0x6082607276816081826186b996b8)) = box27686_27_gram2583_run32 := by decide +kernel

private theorem box27686_27_gram2583_run : box27686_27_gram2581_right.bind (run row27686Orientation.signs 39 0x6082607276816081826186b996b896758675617582738073984387a185a1957197418621762184a061a5819385738073a65376539143635253714031213043a732a78273527375a1a471a371a051) = box27686_27_gram2583_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x6082607276816081826186b996b896758675617582738073984387a185a1957197418621762184a061a5819385738073a65376539143635253714031213043a732a78273527375a1a471a371a051 box27686_27_gram2583_run0_eq (box27686_27_gram2583_run32_eq)

def box27686_27_gram2583 : Tree 12 := .close 39 0x6082607276816081826186b996b896758675617582738073984387a185a1957197418621762184a061a5819385738073a65376539143635253714031213043a732a78273527375a1a471a371a051
private theorem box27686_27_gram2583_checked : box27686_27_gram2583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2581_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2583_run (by decide +kernel)

def box27686_27_gram2581 : Tree 12 := .split 20 0x637276536372765363727653637298402173503184a0327032a787a3a07380739143a37153717031 1 10 (124242844696180) box27686_27_gram2582 box27686_27_gram2583
private theorem box27686_27_gram2581_checked : box27686_27_gram2581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2580_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2581_run box27686_27_gram2581_left_eq box27686_27_gram2581_right_eq box27686_27_gram2582_checked box27686_27_gram2583_checked

private def box27686_27_gram2584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2580_right.bind (run row27686Orientation.signs 19 0x63727653637276536372954121308493543150313270984043a732a787a38073a37153717031))).map Grid.toRows)
private def box27686_27_gram2584_run0 : Option (Grid 12) := box27686_27_gram2584_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2584_run0_eq : (box27686_27_gram2580_right.bind (run row27686Orientation.signs 19 0x63727653637276536372954121308493543150313270984043a732a787a38073a37153717031)) = box27686_27_gram2584_run0 := by decide +kernel

private theorem box27686_27_gram2584_run : box27686_27_gram2580_right.bind (run row27686Orientation.signs 19 0x63727653637276536372954121308493543150313270984043a732a787a38073a37153717031) = box27686_27_gram2584_run0 :=
  box27686_27_gram2584_run0_eq

private def box27686_27_gram2584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2584_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2584_left : Option (Grid 12) := box27686_27_gram2584_leftRows.map Grid.ofRows
private theorem box27686_27_gram2584_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2584_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2584_left := by decide +kernel

private def box27686_27_gram2584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2584_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2584_right : Option (Grid 12) := box27686_27_gram2584_rightRows.map Grid.ofRows
private theorem box27686_27_gram2584_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2584_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2584_right := by decide +kernel

private def box27686_27_gram2585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2584_left.bind (run row27686Orientation.signs 32 0x826186b996b896758675617597838573827387a18621762161a58193a65376539843954391436352537184a082a021a043a7a2735273a073807375a154a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2585_run0 : Option (Grid 12) := box27686_27_gram2585_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2585_run0_eq : (box27686_27_gram2584_left.bind (run row27686Orientation.signs 32 0x826186b996b896758675617597838573827387a18621762161a58193a65376539843954391436352537184a082a021a043a7a2735273a073807375a154a1a471a371a051)) = box27686_27_gram2585_run0 := by decide +kernel

private def box27686_27_gram2585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2585_run0.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_27_gram2585_run32 : Option (Grid 12) := box27686_27_gram2585_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2585_run32_eq : (box27686_27_gram2585_run0.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_27_gram2585_run32 := by decide +kernel

private theorem box27686_27_gram2585_run : box27686_27_gram2584_left.bind (run row27686Orientation.signs 34 0x826186b996b896758675617597838573827387a18621762161a58193a65376539843954391436352537184a082a021a043a7a2735273a073807375a154a1a471a371a051) = box27686_27_gram2585_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x826186b996b896758675617597838573827387a18621762161a58193a65376539843954391436352537184a082a021a043a7a2735273a073807375a154a1a471a371a051 box27686_27_gram2585_run0_eq (box27686_27_gram2585_run32_eq)

def box27686_27_gram2585 : Tree 12 := .close 34 0x826186b996b896758675617597838573827387a18621762161a58193a65376539843954391436352537184a082a021a043a7a2735273a073807375a154a1a471a371a051
private theorem box27686_27_gram2585_checked : box27686_27_gram2585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2584_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2585_run (by decide +kernel)

private def box27686_27_gram2586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2584_right.bind (run row27686Orientation.signs 32 0x826186b996b8967561759843957197418621762184a082a061a581938073a65395439143635252a15371a2714031213043a732a787a3a2735273a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram2586_run0 : Option (Grid 12) := box27686_27_gram2586_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2586_run0_eq : (box27686_27_gram2584_right.bind (run row27686Orientation.signs 32 0x826186b996b8967561759843957197418621762184a082a061a581938073a65395439143635252a15371a2714031213043a732a787a3a2735273a07375a154a1a471a371a051)) = box27686_27_gram2586_run0 := by decide +kernel

private def box27686_27_gram2586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2586_run0.bind (run row27686Orientation.signs 3 0x826186b996b8))).map Grid.toRows)
private def box27686_27_gram2586_run32 : Option (Grid 12) := box27686_27_gram2586_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2586_run32_eq : (box27686_27_gram2586_run0.bind (run row27686Orientation.signs 3 0x826186b996b8)) = box27686_27_gram2586_run32 := by decide +kernel

private theorem box27686_27_gram2586_run : box27686_27_gram2584_right.bind (run row27686Orientation.signs 35 0x826186b996b8967561759843957197418621762184a082a061a581938073a65395439143635252a15371a2714031213043a732a787a3a2735273a07375a154a1a471a371a051) = box27686_27_gram2586_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x826186b996b8967561759843957197418621762184a082a061a581938073a65395439143635252a15371a2714031213043a732a787a3a2735273a07375a154a1a471a371a051 box27686_27_gram2586_run0_eq (box27686_27_gram2586_run32_eq)

def box27686_27_gram2586 : Tree 12 := .close 35 0x826186b996b8967561759843957197418621762184a082a061a581938073a65395439143635252a15371a2714031213043a732a787a3a2735273a07375a154a1a471a371a051
private theorem box27686_27_gram2586_checked : box27686_27_gram2586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2584_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2586_run (by decide +kernel)

def box27686_27_gram2584 : Tree 12 := .split 19 0x63727653637276536372954121308493543150313270984043a732a787a38073a37153717031 1 10 (124242844696180) box27686_27_gram2585 box27686_27_gram2586
private theorem box27686_27_gram2584_checked : box27686_27_gram2584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2580_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2584_run box27686_27_gram2584_left_eq box27686_27_gram2584_right_eq box27686_27_gram2585_checked box27686_27_gram2586_checked

def box27686_27_gram2580 : Tree 12 := .split 7 0x403184a743a787a375a1a471a371 3 7 (97080175932041) box27686_27_gram2581 box27686_27_gram2584
private theorem box27686_27_gram2580_checked : box27686_27_gram2580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2576_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2580_run box27686_27_gram2580_left_eq box27686_27_gram2580_right_eq box27686_27_gram2581_checked box27686_27_gram2584_checked

def box27686_27_gram2576 : Tree 12 := .split 2 0x50737051 1 7 (-61789466856046) box27686_27_gram2577 box27686_27_gram2580
private theorem box27686_27_gram2576_checked : box27686_27_gram2576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2575_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2576_run box27686_27_gram2576_left_eq box27686_27_gram2576_right_eq box27686_27_gram2577_checked box27686_27_gram2580_checked

private def box27686_27_gram2587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2575_right.bind (run row27686Orientation.signs 3 0x5073705175a1))).map Grid.toRows)
private def box27686_27_gram2587_run0 : Option (Grid 12) := box27686_27_gram2587_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2587_run0_eq : (box27686_27_gram2575_right.bind (run row27686Orientation.signs 3 0x5073705175a1)) = box27686_27_gram2587_run0 := by decide +kernel

private theorem box27686_27_gram2587_run : box27686_27_gram2575_right.bind (run row27686Orientation.signs 3 0x5073705175a1) = box27686_27_gram2587_run0 :=
  box27686_27_gram2587_run0_eq

private def box27686_27_gram2587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2587_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2587_left : Option (Grid 12) := box27686_27_gram2587_leftRows.map Grid.ofRows
private theorem box27686_27_gram2587_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2587_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2587_left := by decide +kernel

private def box27686_27_gram2587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2587_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2587_right : Option (Grid 12) := box27686_27_gram2587_rightRows.map Grid.ofRows
private theorem box27686_27_gram2587_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2587_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2587_right := by decide +kernel

private def box27686_27_gram2588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2587_left.bind (run row27686Orientation.signs 32 0x806260818261602182a086b996b898b661a5967598438043a6718621762184a082a086b996756175984380438261762184a082a086b9967561759843804395719741762198a084a061a58493819380737653954391436352a2714031a62198a0a940213043a787a3637261529571a271a3514351a0519741543150314031327021305273765363725471537170513270a2738073914375a1a471a37143713271705175317031))).map Grid.toRows)
private def box27686_27_gram2588_run0 : Option (Grid 12) := box27686_27_gram2588_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2588_run0_eq : (box27686_27_gram2587_left.bind (run row27686Orientation.signs 32 0x806260818261602182a086b996b898b661a5967598438043a6718621762184a082a086b996756175984380438261762184a082a086b9967561759843804395719741762198a084a061a58493819380737653954391436352a2714031a62198a0a940213043a787a3637261529571a271a3514351a0519741543150314031327021305273765363725471537170513270a2738073914375a1a471a37143713271705175317031)) = box27686_27_gram2588_run0 := by decide +kernel

private def box27686_27_gram2588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2588_run0.bind (run row27686Orientation.signs 32 0x806260818261602182a086b996b898b661a5967598438043a6718621762184a082a086b996756175984380438261762184a082a086b9967561759843804395719741762198a084a061a58493819380737653954391436352a2714031a62198a0a940213043a7))).map Grid.toRows)
private def box27686_27_gram2588_run32 : Option (Grid 12) := box27686_27_gram2588_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2588_run32_eq : (box27686_27_gram2588_run0.bind (run row27686Orientation.signs 32 0x806260818261602182a086b996b898b661a5967598438043a6718621762184a082a086b996756175984380438261762184a082a086b9967561759843804395719741762198a084a061a58493819380737653954391436352a2714031a62198a0a940213043a7)) = box27686_27_gram2588_run32 := by decide +kernel

private def box27686_27_gram2588_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2588_run32.bind (run row27686Orientation.signs 19 0x806260818261602182a086b996b898b661a5967598438043a6718621762184a082a086b99675))).map Grid.toRows)
private def box27686_27_gram2588_run64 : Option (Grid 12) := box27686_27_gram2588_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2588_run64_eq : (box27686_27_gram2588_run32.bind (run row27686Orientation.signs 19 0x806260818261602182a086b996b898b661a5967598438043a6718621762184a082a086b99675)) = box27686_27_gram2588_run64 := by decide +kernel

private theorem box27686_27_gram2588_run : box27686_27_gram2587_left.bind (run row27686Orientation.signs 83 0x806260818261602182a086b996b898b661a5967598438043a6718621762184a082a086b996756175984380438261762184a082a086b9967561759843804395719741762198a084a061a58493819380737653954391436352a2714031a62198a0a940213043a787a3637261529571a271a3514351a0519741543150314031327021305273765363725471537170513270a2738073914375a1a471a37143713271705175317031) = box27686_27_gram2588_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x806260818261602182a086b996b898b661a5967598438043a6718621762184a082a086b996756175984380438261762184a082a086b9967561759843804395719741762198a084a061a58493819380737653954391436352a2714031a62198a0a940213043a787a3637261529571a271a3514351a0519741543150314031327021305273765363725471537170513270a2738073914375a1a471a37143713271705175317031 box27686_27_gram2588_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x806260818261602182a086b996b898b661a5967598438043a6718621762184a082a086b996756175984380438261762184a082a086b9967561759843804395719741762198a084a061a58493819380737653954391436352a2714031a62198a0a940213043a7 box27686_27_gram2588_run32_eq (box27686_27_gram2588_run64_eq))

def box27686_27_gram2588 : Tree 12 := .close 83 0x806260818261602182a086b996b898b661a5967598438043a6718621762184a082a086b996756175984380438261762184a082a086b9967561759843804395719741762198a084a061a58493819380737653954391436352a2714031a62198a0a940213043a787a3637261529571a271a3514351a0519741543150314031327021305273765363725471537170513270a2738073914375a1a471a37143713271705175317031
private theorem box27686_27_gram2588_checked : box27686_27_gram2588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2587_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2588_run (by decide +kernel)

private def box27686_27_gram2589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2587_right.bind (run row27686Orientation.signs 11 0x76536372327054715371705132a775a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2589_run0 : Option (Grid 12) := box27686_27_gram2589_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2589_run0_eq : (box27686_27_gram2587_right.bind (run row27686Orientation.signs 11 0x76536372327054715371705132a775a1a471a3717031)) = box27686_27_gram2589_run0 := by decide +kernel

private theorem box27686_27_gram2589_run : box27686_27_gram2587_right.bind (run row27686Orientation.signs 11 0x76536372327054715371705132a775a1a471a3717031) = box27686_27_gram2589_run0 :=
  box27686_27_gram2589_run0_eq

private def box27686_27_gram2589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2589_run0 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram2589_left : Option (Grid 12) := box27686_27_gram2589_leftRows.map Grid.ofRows
private theorem box27686_27_gram2589_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2589_run0 0 0 3 7 (97080175932041) false = box27686_27_gram2589_left := by decide +kernel

private def box27686_27_gram2589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2589_run0 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram2589_right : Option (Grid 12) := box27686_27_gram2589_rightRows.map Grid.ofRows
private theorem box27686_27_gram2589_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2589_run0 0 0 3 7 (97080175932041) true = box27686_27_gram2589_right := by decide +kernel

private def box27686_27_gram2590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2589_left.bind (run row27686Orientation.signs 32 0x98b686a585a38573a3828732a671826186b996b898b661a5a67196718621762186b9967561757621984061a5819376539571a62198a084a0a94097402130a27382738073975395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2590_run0 : Option (Grid 12) := box27686_27_gram2590_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2590_run0_eq : (box27686_27_gram2589_left.bind (run row27686Orientation.signs 32 0x98b686a585a38573a3828732a671826186b996b898b661a5a67196718621762186b9967561757621984061a5819376539571a62198a084a0a94097402130a27382738073975395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270)) = box27686_27_gram2590_run0 := by decide +kernel

private def box27686_27_gram2590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2590_run0.bind (run row27686Orientation.signs 25 0x98b686a585a38573a3828732a671826186b996b898b661a5a67196718621762186b9967561757621984061a5819376539571))).map Grid.toRows)
private def box27686_27_gram2590_run32 : Option (Grid 12) := box27686_27_gram2590_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2590_run32_eq : (box27686_27_gram2590_run0.bind (run row27686Orientation.signs 25 0x98b686a585a38573a3828732a671826186b996b898b661a5a67196718621762186b9967561757621984061a5819376539571)) = box27686_27_gram2590_run32 := by decide +kernel

private theorem box27686_27_gram2590_run : box27686_27_gram2589_left.bind (run row27686Orientation.signs 57 0x98b686a585a38573a3828732a671826186b996b898b661a5a67196718621762186b9967561757621984061a5819376539571a62198a084a0a94097402130a27382738073975395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270) = box27686_27_gram2590_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x98b686a585a38573a3828732a671826186b996b898b661a5a67196718621762186b9967561757621984061a5819376539571a62198a084a0a94097402130a27382738073975395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270 box27686_27_gram2590_run0_eq (box27686_27_gram2590_run32_eq)

def box27686_27_gram2590 : Tree 12 := .close 57 0x98b686a585a38573a3828732a671826186b996b898b661a5a67196718621762186b9967561757621984061a5819376539571a62198a084a0a94097402130a27382738073975395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270
private theorem box27686_27_gram2590_checked : box27686_27_gram2590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2589_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2590_run (by decide +kernel)

private def box27686_27_gram2591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2589_right.bind (run row27686Orientation.signs 32 0x409884a798b696718761862186b996b898b661a59675a6718621762182a0984086b99675617581939571762198a084a0a94021308273807397537653954391436352615252a1a271a0519541503140313270213084a743a732a787a3a27352736372a37153717031))).map Grid.toRows)
private def box27686_27_gram2591_run0 : Option (Grid 12) := box27686_27_gram2591_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2591_run0_eq : (box27686_27_gram2589_right.bind (run row27686Orientation.signs 32 0x409884a798b696718761862186b996b898b661a59675a6718621762182a0984086b99675617581939571762198a084a0a94021308273807397537653954391436352615252a1a271a0519541503140313270213084a743a732a787a3a27352736372a37153717031)) = box27686_27_gram2591_run0 := by decide +kernel

private def box27686_27_gram2591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2591_run0.bind (run row27686Orientation.signs 20 0x409884a798b696718761862186b996b898b661a59675a6718621762182a0984086b9967561758193))).map Grid.toRows)
private def box27686_27_gram2591_run32 : Option (Grid 12) := box27686_27_gram2591_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2591_run32_eq : (box27686_27_gram2591_run0.bind (run row27686Orientation.signs 20 0x409884a798b696718761862186b996b898b661a59675a6718621762182a0984086b9967561758193)) = box27686_27_gram2591_run32 := by decide +kernel

private theorem box27686_27_gram2591_run : box27686_27_gram2589_right.bind (run row27686Orientation.signs 52 0x409884a798b696718761862186b996b898b661a59675a6718621762182a0984086b99675617581939571762198a084a0a94021308273807397537653954391436352615252a1a271a0519541503140313270213084a743a732a787a3a27352736372a37153717031) = box27686_27_gram2591_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409884a798b696718761862186b996b898b661a59675a6718621762182a0984086b99675617581939571762198a084a0a94021308273807397537653954391436352615252a1a271a0519541503140313270213084a743a732a787a3a27352736372a37153717031 box27686_27_gram2591_run0_eq (box27686_27_gram2591_run32_eq)

def box27686_27_gram2591 : Tree 12 := .close 52 0x409884a798b696718761862186b996b898b661a59675a6718621762182a0984086b99675617581939571762198a084a0a94021308273807397537653954391436352615252a1a271a0519541503140313270213084a743a732a787a3a27352736372a37153717031
private theorem box27686_27_gram2591_checked : box27686_27_gram2591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2589_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2591_run (by decide +kernel)

def box27686_27_gram2589 : Tree 12 := .split 11 0x76536372327054715371705132a775a1a471a3717031 3 7 (97080175932041) box27686_27_gram2590 box27686_27_gram2591
private theorem box27686_27_gram2589_checked : box27686_27_gram2589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2587_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2589_run box27686_27_gram2589_left_eq box27686_27_gram2589_right_eq box27686_27_gram2590_checked box27686_27_gram2591_checked

def box27686_27_gram2587 : Tree 12 := .split 3 0x5073705175a1 1 7 (-61789466856046) box27686_27_gram2588 box27686_27_gram2589
private theorem box27686_27_gram2587_checked : box27686_27_gram2587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2575_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2587_run box27686_27_gram2587_left_eq box27686_27_gram2587_right_eq box27686_27_gram2588_checked box27686_27_gram2589_checked

def box27686_27_gram2575 : Tree 12 := .split 3 0x954154314371 1 10 (129890654105473) box27686_27_gram2576 box27686_27_gram2587
private theorem box27686_27_gram2575_checked : box27686_27_gram2575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2574_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2575_run box27686_27_gram2575_left_eq box27686_27_gram2575_right_eq box27686_27_gram2576_checked box27686_27_gram2587_checked

private def box27686_27_gram2592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2574_right.bind (run row27686Orientation.signs 6 0xa2735073a371537132717531))).map Grid.toRows)
private def box27686_27_gram2592_run0 : Option (Grid 12) := box27686_27_gram2592_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2592_run0_eq : (box27686_27_gram2574_right.bind (run row27686Orientation.signs 6 0xa2735073a371537132717531)) = box27686_27_gram2592_run0 := by decide +kernel

private theorem box27686_27_gram2592_run : box27686_27_gram2574_right.bind (run row27686Orientation.signs 6 0xa2735073a371537132717531) = box27686_27_gram2592_run0 :=
  box27686_27_gram2592_run0_eq

private def box27686_27_gram2592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2592_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2592_left : Option (Grid 12) := box27686_27_gram2592_leftRows.map Grid.ofRows
private theorem box27686_27_gram2592_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2592_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2592_left := by decide +kernel

private def box27686_27_gram2592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2592_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2592_right : Option (Grid 12) := box27686_27_gram2592_rightRows.map Grid.ofRows
private theorem box27686_27_gram2592_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2592_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2592_right := by decide +kernel

private def box27686_27_gram2593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2592_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_27_gram2593_run0 : Option (Grid 12) := box27686_27_gram2593_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2593_run0_eq : (box27686_27_gram2592_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_27_gram2593_run0 := by decide +kernel

private theorem box27686_27_gram2593_run : box27686_27_gram2592_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_27_gram2593_run0 :=
  box27686_27_gram2593_run0_eq

private def box27686_27_gram2593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2593_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2593_left : Option (Grid 12) := box27686_27_gram2593_leftRows.map Grid.ofRows
private theorem box27686_27_gram2593_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2593_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2593_left := by decide +kernel

private def box27686_27_gram2593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2593_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2593_right : Option (Grid 12) := box27686_27_gram2593_rightRows.map Grid.ofRows
private theorem box27686_27_gram2593_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2593_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2593_right := by decide +kernel

private def box27686_27_gram2594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2593_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_27_gram2594_run0 : Option (Grid 12) := box27686_27_gram2594_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2594_run0_eq : (box27686_27_gram2593_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_27_gram2594_run0 := by decide +kernel

private theorem box27686_27_gram2594_run : box27686_27_gram2593_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_27_gram2594_run0 :=
  box27686_27_gram2594_run0_eq

def box27686_27_gram2594 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_27_gram2594_checked : box27686_27_gram2594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2593_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2594_run (by decide +kernel)

private def box27686_27_gram2595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2593_right.bind (run row27686Orientation.signs 32 0x804384a0804384a0804384a0804384a0804384a0804384a0804384a08043403184a084934351a051503198a03270a94080735471537170515031403143a787a3a07375a1a471a37153717031))).map Grid.toRows)
private def box27686_27_gram2595_run0 : Option (Grid 12) := box27686_27_gram2595_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2595_run0_eq : (box27686_27_gram2593_right.bind (run row27686Orientation.signs 32 0x804384a0804384a0804384a0804384a0804384a0804384a0804384a08043403184a084934351a051503198a03270a94080735471537170515031403143a787a3a07375a1a471a37153717031)) = box27686_27_gram2595_run0 := by decide +kernel

private def box27686_27_gram2595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2595_run0.bind (run row27686Orientation.signs 6 0x804384a0804384a0804384a0))).map Grid.toRows)
private def box27686_27_gram2595_run32 : Option (Grid 12) := box27686_27_gram2595_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2595_run32_eq : (box27686_27_gram2595_run0.bind (run row27686Orientation.signs 6 0x804384a0804384a0804384a0)) = box27686_27_gram2595_run32 := by decide +kernel

private theorem box27686_27_gram2595_run : box27686_27_gram2593_right.bind (run row27686Orientation.signs 38 0x804384a0804384a0804384a0804384a0804384a0804384a0804384a08043403184a084934351a051503198a03270a94080735471537170515031403143a787a3a07375a1a471a37153717031) = box27686_27_gram2595_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x804384a0804384a0804384a0804384a0804384a0804384a0804384a08043403184a084934351a051503198a03270a94080735471537170515031403143a787a3a07375a1a471a37153717031 box27686_27_gram2595_run0_eq (box27686_27_gram2595_run32_eq)

private def box27686_27_gram2595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2595_run32 0 0 3 7 (108856998027149) false).map Grid.toRows)
private def box27686_27_gram2595_left : Option (Grid 12) := box27686_27_gram2595_leftRows.map Grid.ofRows
private theorem box27686_27_gram2595_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2595_run32 0 0 3 7 (108856998027149) false = box27686_27_gram2595_left := by decide +kernel

private def box27686_27_gram2595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2595_run32 0 0 3 7 (108856998027149) true).map Grid.toRows)
private def box27686_27_gram2595_right : Option (Grid 12) := box27686_27_gram2595_rightRows.map Grid.ofRows
private theorem box27686_27_gram2595_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2595_run32 0 0 3 7 (108856998027149) true = box27686_27_gram2595_right := by decide +kernel

private def box27686_27_gram2596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2595_left.bind (run row27686Orientation.signs 32 0x98b696758621762182a086b996b896756175984380438621762184a082a061a5804376a2957197419541a62184a08043615252a1a27154314031213043a732a75273a0739143a3715371703132709840))).map Grid.toRows)
private def box27686_27_gram2596_run0 : Option (Grid 12) := box27686_27_gram2596_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2596_run0_eq : (box27686_27_gram2595_left.bind (run row27686Orientation.signs 32 0x98b696758621762182a086b996b896756175984380438621762184a082a061a5804376a2957197419541a62184a08043615252a1a27154314031213043a732a75273a0739143a3715371703132709840)) = box27686_27_gram2596_run0 := by decide +kernel

private def box27686_27_gram2596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2596_run0.bind (run row27686Orientation.signs 8 0x98b696758621762182a086b996b89675))).map Grid.toRows)
private def box27686_27_gram2596_run32 : Option (Grid 12) := box27686_27_gram2596_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2596_run32_eq : (box27686_27_gram2596_run0.bind (run row27686Orientation.signs 8 0x98b696758621762182a086b996b89675)) = box27686_27_gram2596_run32 := by decide +kernel

private theorem box27686_27_gram2596_run : box27686_27_gram2595_left.bind (run row27686Orientation.signs 40 0x98b696758621762182a086b996b896756175984380438621762184a082a061a5804376a2957197419541a62184a08043615252a1a27154314031213043a732a75273a0739143a3715371703132709840) = box27686_27_gram2596_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b696758621762182a086b996b896756175984380438621762184a082a061a5804376a2957197419541a62184a08043615252a1a27154314031213043a732a75273a0739143a3715371703132709840 box27686_27_gram2596_run0_eq (box27686_27_gram2596_run32_eq)

def box27686_27_gram2596 : Tree 12 := .close 40 0x98b696758621762182a086b996b896756175984380438621762184a082a061a5804376a2957197419541a62184a08043615252a1a27154314031213043a732a75273a0739143a3715371703132709840
private theorem box27686_27_gram2596_checked : box27686_27_gram2596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2595_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2596_run (by decide +kernel)

private def box27686_27_gram2597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2595_right.bind (run row27686Orientation.signs 32 0x826182a086b996b8967561759753984380439571a2718621762184a082a09540213043a7a073765391439043804361529571a271a451a35154315031403184a0327098402130632043a732a75273a07391438043a37153714371327197317531703184a0))).map Grid.toRows)
private def box27686_27_gram2597_run0 : Option (Grid 12) := box27686_27_gram2597_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2597_run0_eq : (box27686_27_gram2595_right.bind (run row27686Orientation.signs 32 0x826182a086b996b8967561759753984380439571a2718621762184a082a09540213043a7a073765391439043804361529571a271a451a35154315031403184a0327098402130632043a732a75273a07391438043a37153714371327197317531703184a0)) = box27686_27_gram2597_run0 := by decide +kernel

private def box27686_27_gram2597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2597_run0.bind (run row27686Orientation.signs 18 0x826182a086b996b8967561759753984380439571a2718621762184a082a09540213043a7))).map Grid.toRows)
private def box27686_27_gram2597_run32 : Option (Grid 12) := box27686_27_gram2597_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2597_run32_eq : (box27686_27_gram2597_run0.bind (run row27686Orientation.signs 18 0x826182a086b996b8967561759753984380439571a2718621762184a082a09540213043a7)) = box27686_27_gram2597_run32 := by decide +kernel

private theorem box27686_27_gram2597_run : box27686_27_gram2595_right.bind (run row27686Orientation.signs 50 0x826182a086b996b8967561759753984380439571a2718621762184a082a09540213043a7a073765391439043804361529571a271a451a35154315031403184a0327098402130632043a732a75273a07391438043a37153714371327197317531703184a0) = box27686_27_gram2597_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x826182a086b996b8967561759753984380439571a2718621762184a082a09540213043a7a073765391439043804361529571a271a451a35154315031403184a0327098402130632043a732a75273a07391438043a37153714371327197317531703184a0 box27686_27_gram2597_run0_eq (box27686_27_gram2597_run32_eq)

def box27686_27_gram2597 : Tree 12 := .close 50 0x826182a086b996b8967561759753984380439571a2718621762184a082a09540213043a7a073765391439043804361529571a271a451a35154315031403184a0327098402130632043a732a75273a07391438043a37153714371327197317531703184a0
private theorem box27686_27_gram2597_checked : box27686_27_gram2597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2595_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2597_run (by decide +kernel)

def box27686_27_gram2595 : Tree 12 := .split 38 0x804384a0804384a0804384a0804384a0804384a0804384a0804384a08043403184a084934351a051503198a03270a94080735471537170515031403143a787a3a07375a1a471a37153717031 3 7 (108856998027149) box27686_27_gram2596 box27686_27_gram2597
private theorem box27686_27_gram2595_checked : box27686_27_gram2595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2593_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2595_run box27686_27_gram2595_left_eq box27686_27_gram2595_right_eq box27686_27_gram2596_checked box27686_27_gram2597_checked

def box27686_27_gram2593 : Tree 12 := .split 1 0xa051 1 7 (-61789466856046) box27686_27_gram2594 box27686_27_gram2595
private theorem box27686_27_gram2593_checked : box27686_27_gram2593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2592_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2593_run box27686_27_gram2593_left_eq box27686_27_gram2593_right_eq box27686_27_gram2594_checked box27686_27_gram2595_checked

private def box27686_27_gram2598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2592_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032a7a3515031537175a1))).map Grid.toRows)
private def box27686_27_gram2598_run0 : Option (Grid 12) := box27686_27_gram2598_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2598_run0_eq : (box27686_27_gram2592_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032a7a3515031537175a1)) = box27686_27_gram2598_run0 := by decide +kernel

private theorem box27686_27_gram2598_run : box27686_27_gram2592_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032a7a3515031537175a1) = box27686_27_gram2598_run0 :=
  box27686_27_gram2598_run0_eq

private def box27686_27_gram2598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2598_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram2598_left : Option (Grid 12) := box27686_27_gram2598_leftRows.map Grid.ofRows
private theorem box27686_27_gram2598_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2598_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram2598_left := by decide +kernel

private def box27686_27_gram2598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2598_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram2598_right : Option (Grid 12) := box27686_27_gram2598_rightRows.map Grid.ofRows
private theorem box27686_27_gram2598_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2598_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram2598_right := by decide +kernel

private def box27686_27_gram2599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2598_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_27_gram2599_run0 : Option (Grid 12) := box27686_27_gram2599_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2599_run0_eq : (box27686_27_gram2598_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_27_gram2599_run0 := by decide +kernel

private theorem box27686_27_gram2599_run : box27686_27_gram2598_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_27_gram2599_run0 :=
  box27686_27_gram2599_run0_eq

def box27686_27_gram2599 : Tree 12 := .close 2 0xa1757531
private theorem box27686_27_gram2599_checked : box27686_27_gram2599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2598_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2599_run (by decide +kernel)

private def box27686_27_gram2600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2598_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954086b9967561759571a2714031762198a0a9409540213032a761a5975376539143a3514351a05150314031a621327095402130615254715371a271527170519541543132702130632032a7807375a1a471a371437170517031))).map Grid.toRows)
private def box27686_27_gram2600_run0 : Option (Grid 12) := box27686_27_gram2600_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2600_run0_eq : (box27686_27_gram2598_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954086b9967561759571a2714031762198a0a9409540213032a761a5975376539143a3514351a05150314031a621327095402130615254715371a271527170519541543132702130632032a7807375a1a471a371437170517031)) = box27686_27_gram2600_run0 := by decide +kernel

private def box27686_27_gram2600_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2600_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954086b9967561759571a2714031762198a0a9409540213032a7))).map Grid.toRows)
private def box27686_27_gram2600_run32 : Option (Grid 12) := box27686_27_gram2600_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2600_run32_eq : (box27686_27_gram2600_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69671862186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954086b9967561759571a2714031762198a0a9409540213032a7)) = box27686_27_gram2600_run32 := by decide +kernel

private def box27686_27_gram2600_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2600_run32.bind (run row27686Orientation.signs 6 0x86b996b898b69671862186b9))).map Grid.toRows)
private def box27686_27_gram2600_run64 : Option (Grid 12) := box27686_27_gram2600_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2600_run64_eq : (box27686_27_gram2600_run32.bind (run row27686Orientation.signs 6 0x86b996b898b69671862186b9)) = box27686_27_gram2600_run64 := by decide +kernel

private theorem box27686_27_gram2600_run : box27686_27_gram2598_right.bind (run row27686Orientation.signs 70 0x86b996b898b69671862186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954086b9967561759571a2714031762198a0a9409540213032a761a5975376539143a3514351a05150314031a621327095402130615254715371a271527170519541543132702130632032a7807375a1a471a371437170517031) = box27686_27_gram2600_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x86b996b898b69671862186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954086b9967561759571a2714031762198a0a9409540213032a761a5975376539143a3514351a05150314031a621327095402130615254715371a271527170519541543132702130632032a7807375a1a471a371437170517031 box27686_27_gram2600_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x86b996b898b69671862186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954086b9967561759571a2714031762198a0a9409540213032a7 box27686_27_gram2600_run32_eq (box27686_27_gram2600_run64_eq))

def box27686_27_gram2600 : Tree 12 := .close 70 0x86b996b898b69671862186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954086b9967561759571a2714031762198a0a9409540213032a761a5975376539143a3514351a05150314031a621327095402130615254715371a271527170519541543132702130632032a7807375a1a471a371437170517031
private theorem box27686_27_gram2600_checked : box27686_27_gram2600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2598_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2600_run (by decide +kernel)

def box27686_27_gram2598 : Tree 12 := .split 11 0x32102130321021303210213032a7a3515031537175a1 1 7 (-61789466856046) box27686_27_gram2599 box27686_27_gram2600
private theorem box27686_27_gram2598_checked : box27686_27_gram2598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2592_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2598_run box27686_27_gram2598_left_eq box27686_27_gram2598_right_eq box27686_27_gram2599_checked box27686_27_gram2600_checked

def box27686_27_gram2592 : Tree 12 := .split 6 0xa2735073a371537132717531 1 10 (129890654105473) box27686_27_gram2593 box27686_27_gram2598
private theorem box27686_27_gram2592_checked : box27686_27_gram2592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2574_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2592_run box27686_27_gram2592_left_eq box27686_27_gram2592_right_eq box27686_27_gram2593_checked box27686_27_gram2598_checked

def box27686_27_gram2574 : Tree 12 := .split 1 0x75a1 3 7 (102968586979595) box27686_27_gram2575 box27686_27_gram2592
theorem box27686_27_gram2574_checked : box27686_27_gram2574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2573_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2574_run box27686_27_gram2574_left_eq box27686_27_gram2574_right_eq box27686_27_gram2575_checked box27686_27_gram2592_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
