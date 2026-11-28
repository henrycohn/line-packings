module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram2735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2734_left.bind (run row27686Orientation.signs 3 0x954154314371))).map Grid.toRows)
private def box27686_28_gram2735_run0 : Option (Grid 12) := box27686_28_gram2735_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2735_run0_eq : (box27686_28_gram2734_left.bind (run row27686Orientation.signs 3 0x954154314371)) = box27686_28_gram2735_run0 := by decide +kernel

private theorem box27686_28_gram2735_run : box27686_28_gram2734_left.bind (run row27686Orientation.signs 3 0x954154314371) = box27686_28_gram2735_run0 :=
  box27686_28_gram2735_run0_eq

private def box27686_28_gram2735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2735_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2735_left : Option (Grid 12) := box27686_28_gram2735_leftRows.map Grid.ofRows
private theorem box27686_28_gram2735_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2735_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2735_left := by decide +kernel

private def box27686_28_gram2735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2735_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2735_right : Option (Grid 12) := box27686_28_gram2735_rightRows.map Grid.ofRows
private theorem box27686_28_gram2735_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2735_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2735_right := by decide +kernel

private def box27686_28_gram2736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2735_left.bind (run row27686Orientation.signs 2 0x50737051))).map Grid.toRows)
private def box27686_28_gram2736_run0 : Option (Grid 12) := box27686_28_gram2736_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2736_run0_eq : (box27686_28_gram2735_left.bind (run row27686Orientation.signs 2 0x50737051)) = box27686_28_gram2736_run0 := by decide +kernel

private theorem box27686_28_gram2736_run : box27686_28_gram2735_left.bind (run row27686Orientation.signs 2 0x50737051) = box27686_28_gram2736_run0 :=
  box27686_28_gram2736_run0_eq

private def box27686_28_gram2736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2736_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2736_left : Option (Grid 12) := box27686_28_gram2736_leftRows.map Grid.ofRows
private theorem box27686_28_gram2736_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2736_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2736_left := by decide +kernel

private def box27686_28_gram2736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2736_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2736_right : Option (Grid 12) := box27686_28_gram2736_rightRows.map Grid.ofRows
private theorem box27686_28_gram2736_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2736_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2736_right := by decide +kernel

private def box27686_28_gram2737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2736_left.bind (run row27686Orientation.signs 31 0x76538043637284a080434351a0515031403184a03270807354715371a0517051503184a743a787a3a273a07375a1a471a371637153714371327175317031))).map Grid.toRows)
private def box27686_28_gram2737_run0 : Option (Grid 12) := box27686_28_gram2737_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2737_run0_eq : (box27686_28_gram2736_left.bind (run row27686Orientation.signs 31 0x76538043637284a080434351a0515031403184a03270807354715371a0517051503184a743a787a3a273a07375a1a471a371637153714371327175317031)) = box27686_28_gram2737_run0 := by decide +kernel

private theorem box27686_28_gram2737_run : box27686_28_gram2736_left.bind (run row27686Orientation.signs 31 0x76538043637284a080434351a0515031403184a03270807354715371a0517051503184a743a787a3a273a07375a1a471a371637153714371327175317031) = box27686_28_gram2737_run0 :=
  box27686_28_gram2737_run0_eq

private def box27686_28_gram2737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2737_run0 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram2737_left : Option (Grid 12) := box27686_28_gram2737_leftRows.map Grid.ofRows
private theorem box27686_28_gram2737_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2737_run0 0 0 3 7 (97407459372753) false = box27686_28_gram2737_left := by decide +kernel

private def box27686_28_gram2737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2737_run0 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram2737_right : Option (Grid 12) := box27686_28_gram2737_rightRows.map Grid.ofRows
private theorem box27686_28_gram2737_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2737_run0 0 0 3 7 (97407459372753) true = box27686_28_gram2737_right := by decide +kernel

private def box27686_28_gram2738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2737_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b89675617586217621617598436152763284a082a080737653954363529571a27132709740213043a787a381935273975391436372a3714371703132709840))).map Grid.toRows)
private def box27686_28_gram2738_run0 : Option (Grid 12) := box27686_28_gram2738_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2738_run0_eq : (box27686_28_gram2737_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b89675617586217621617598436152763284a082a080737653954363529571a27132709740213043a787a381935273975391436372a3714371703132709840)) = box27686_28_gram2738_run0 := by decide +kernel

private def box27686_28_gram2738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2738_run0.bind (run row27686Orientation.signs 5 0x108381a280a2826186b9))).map Grid.toRows)
private def box27686_28_gram2738_run32 : Option (Grid 12) := box27686_28_gram2738_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2738_run32_eq : (box27686_28_gram2738_run0.bind (run row27686Orientation.signs 5 0x108381a280a2826186b9)) = box27686_28_gram2738_run32 := by decide +kernel

private theorem box27686_28_gram2738_run : box27686_28_gram2737_left.bind (run row27686Orientation.signs 37 0x108381a280a2826186b996b89675617586217621617598436152763284a082a080737653954363529571a27132709740213043a787a381935273975391436372a3714371703132709840) = box27686_28_gram2738_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x108381a280a2826186b996b89675617586217621617598436152763284a082a080737653954363529571a27132709740213043a787a381935273975391436372a3714371703132709840 box27686_28_gram2738_run0_eq (box27686_28_gram2738_run32_eq)

def box27686_28_gram2738 : Tree 12 := .close 37 0x108381a280a2826186b996b89675617586217621617598436152763284a082a080737653954363529571a27132709740213043a787a381935273975391436372a3714371703132709840
private theorem box27686_28_gram2738_checked : box27686_28_gram2738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2737_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2738_run (by decide +kernel)

private def box27686_28_gram2739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2737_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a761758193a0738073914361527632a271a4515431403187a032702130632043a7a37560755273807397537653a3716371537132717531703187a09840))).map Grid.toRows)
private def box27686_28_gram2739_run0 : Option (Grid 12) := box27686_28_gram2739_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2739_run0_eq : (box27686_28_gram2737_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a761758193a0738073914361527632a271a4515431403187a032702130632043a7a37560755273807397537653a3716371537132717531703187a09840)) = box27686_28_gram2739_run0 := by decide +kernel

private def box27686_28_gram2739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2739_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967563759843954395718621762184a082a09740))).map Grid.toRows)
private def box27686_28_gram2739_run32 : Option (Grid 12) := box27686_28_gram2739_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2739_run32_eq : (box27686_28_gram2739_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967563759843954395718621762184a082a09740)) = box27686_28_gram2739_run32 := by decide +kernel

private theorem box27686_28_gram2739_run : box27686_28_gram2737_right.bind (run row27686Orientation.signs 46 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a761758193a0738073914361527632a271a4515431403187a032702130632043a7a37560755273807397537653a3716371537132717531703187a09840) = box27686_28_gram2739_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a761758193a0738073914361527632a271a4515431403187a032702130632043a7a37560755273807397537653a3716371537132717531703187a09840 box27686_28_gram2739_run0_eq (box27686_28_gram2739_run32_eq)

def box27686_28_gram2739 : Tree 12 := .close 46 0x63b996b8b39898b6967563759843954395718621762184a082a09740213043a761758193a0738073914361527632a271a4515431403187a032702130632043a7a37560755273807397537653a3716371537132717531703187a09840
private theorem box27686_28_gram2739_checked : box27686_28_gram2739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2737_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2739_run (by decide +kernel)

def box27686_28_gram2737 : Tree 12 := .split 31 0x76538043637284a080434351a0515031403184a03270807354715371a0517051503184a743a787a3a273a07375a1a471a371637153714371327175317031 3 7 (97407459372753) box27686_28_gram2738 box27686_28_gram2739
private theorem box27686_28_gram2737_checked : box27686_28_gram2737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2736_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2737_run box27686_28_gram2737_left_eq box27686_28_gram2737_right_eq box27686_28_gram2738_checked box27686_28_gram2739_checked

private def box27686_28_gram2740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2736_right.bind (run row27686Orientation.signs 13 0x984084a0a0518073403184a743a787a3a07375a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2740_run0 : Option (Grid 12) := box27686_28_gram2740_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2740_run0_eq : (box27686_28_gram2736_right.bind (run row27686Orientation.signs 13 0x984084a0a0518073403184a743a787a3a07375a1a471a3717031)) = box27686_28_gram2740_run0 := by decide +kernel

private theorem box27686_28_gram2740_run : box27686_28_gram2736_right.bind (run row27686Orientation.signs 13 0x984084a0a0518073403184a743a787a3a07375a1a471a3717031) = box27686_28_gram2740_run0 :=
  box27686_28_gram2740_run0_eq

private def box27686_28_gram2740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2740_run0 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram2740_left : Option (Grid 12) := box27686_28_gram2740_leftRows.map Grid.ofRows
private theorem box27686_28_gram2740_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2740_run0 0 0 3 7 (97407459372753) false = box27686_28_gram2740_left := by decide +kernel

private def box27686_28_gram2740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2740_run0 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram2740_right : Option (Grid 12) := box27686_28_gram2740_rightRows.map Grid.ofRows
private theorem box27686_28_gram2740_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2740_run0 0 0 3 7 (97407459372753) true = box27686_28_gram2740_right := by decide +kernel

private def box27686_28_gram2741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2740_left.bind (run row27686Orientation.signs 18 0x63727653637276536372765363728193217391435031327043a732a78493a37153717031))).map Grid.toRows)
private def box27686_28_gram2741_run0 : Option (Grid 12) := box27686_28_gram2741_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2741_run0_eq : (box27686_28_gram2740_left.bind (run row27686Orientation.signs 18 0x63727653637276536372765363728193217391435031327043a732a78493a37153717031)) = box27686_28_gram2741_run0 := by decide +kernel

private theorem box27686_28_gram2741_run : box27686_28_gram2740_left.bind (run row27686Orientation.signs 18 0x63727653637276536372765363728193217391435031327043a732a78493a37153717031) = box27686_28_gram2741_run0 :=
  box27686_28_gram2741_run0_eq

private def box27686_28_gram2741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2741_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2741_left : Option (Grid 12) := box27686_28_gram2741_leftRows.map Grid.ofRows
private theorem box27686_28_gram2741_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2741_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2741_left := by decide +kernel

private def box27686_28_gram2741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2741_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2741_right : Option (Grid 12) := box27686_28_gram2741_rightRows.map Grid.ofRows
private theorem box27686_28_gram2741_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2741_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2741_right := by decide +kernel

private def box27686_28_gram2742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2741_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b89675867561759783857382738073984387a197418621762184a061a58193a6537653984395439143635295715371403184a021a043a787a39783a27382735273a073807387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2742_run0 : Option (Grid 12) := box27686_28_gram2742_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2742_run0_eq : (box27686_28_gram2741_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b89675867561759783857382738073984387a197418621762184a061a58193a6537653984395439143635295715371403184a021a043a787a39783a27382735273a073807387a175a154a1a471a371a051)) = box27686_28_gram2742_run0 := by decide +kernel

private def box27686_28_gram2742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2742_run0.bind (run row27686Orientation.signs 15 0x6082607276816081826186b996b896758675617597838573827380739843))).map Grid.toRows)
private def box27686_28_gram2742_run32 : Option (Grid 12) := box27686_28_gram2742_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2742_run32_eq : (box27686_28_gram2742_run0.bind (run row27686Orientation.signs 15 0x6082607276816081826186b996b896758675617597838573827380739843)) = box27686_28_gram2742_run32 := by decide +kernel

private theorem box27686_28_gram2742_run : box27686_28_gram2741_left.bind (run row27686Orientation.signs 47 0x6082607276816081826186b996b89675867561759783857382738073984387a197418621762184a061a58193a6537653984395439143635295715371403184a021a043a787a39783a27382735273a073807387a175a154a1a471a371a051) = box27686_28_gram2742_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x6082607276816081826186b996b89675867561759783857382738073984387a197418621762184a061a58193a6537653984395439143635295715371403184a021a043a787a39783a27382735273a073807387a175a154a1a471a371a051 box27686_28_gram2742_run0_eq (box27686_28_gram2742_run32_eq)

def box27686_28_gram2742 : Tree 12 := .close 47 0x6082607276816081826186b996b89675867561759783857382738073984387a197418621762184a061a58193a6537653984395439143635295715371403184a021a043a787a39783a27382735273a073807387a175a154a1a471a371a051
private theorem box27686_28_gram2742_checked : box27686_28_gram2742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2741_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2742_run (by decide +kernel)

private def box27686_28_gram2743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2741_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8967561759843957197418621762184a061a5819382738073a6537653914363525371213043a732a787a3527375a182a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2743_run0 : Option (Grid 12) := box27686_28_gram2743_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2743_run0_eq : (box27686_28_gram2741_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b8967561759843957197418621762184a061a5819382738073a6537653914363525371213043a732a787a3527375a182a1a471a371a051)) = box27686_28_gram2743_run0 := by decide +kernel

private def box27686_28_gram2743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2743_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_28_gram2743_run32 : Option (Grid 12) := box27686_28_gram2743_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2743_run32_eq : (box27686_28_gram2743_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_28_gram2743_run32 := by decide +kernel

private theorem box27686_28_gram2743_run : box27686_28_gram2741_right.bind (run row27686Orientation.signs 33 0x98b696718621762186b996b8967561759843957197418621762184a061a5819382738073a6537653914363525371213043a732a787a3527375a182a1a471a371a051) = box27686_28_gram2743_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b696718621762186b996b8967561759843957197418621762184a061a5819382738073a6537653914363525371213043a732a787a3527375a182a1a471a371a051 box27686_28_gram2743_run0_eq (box27686_28_gram2743_run32_eq)

def box27686_28_gram2743 : Tree 12 := .close 33 0x98b696718621762186b996b8967561759843957197418621762184a061a5819382738073a6537653914363525371213043a732a787a3527375a182a1a471a371a051
private theorem box27686_28_gram2743_checked : box27686_28_gram2743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2741_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2743_run (by decide +kernel)

def box27686_28_gram2741 : Tree 12 := .split 18 0x63727653637276536372765363728193217391435031327043a732a78493a37153717031 1 10 (124597981196696) box27686_28_gram2742 box27686_28_gram2743
private theorem box27686_28_gram2741_checked : box27686_28_gram2741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2740_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2741_run box27686_28_gram2741_left_eq box27686_28_gram2741_right_eq box27686_28_gram2742_checked box27686_28_gram2743_checked

private def box27686_28_gram2744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2740_right.bind (run row27686Orientation.signs 17 0x63727653637221308493807397537653914363725031327032a787a3a37153717031))).map Grid.toRows)
private def box27686_28_gram2744_run0 : Option (Grid 12) := box27686_28_gram2744_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2744_run0_eq : (box27686_28_gram2740_right.bind (run row27686Orientation.signs 17 0x63727653637221308493807397537653914363725031327032a787a3a37153717031)) = box27686_28_gram2744_run0 := by decide +kernel

private theorem box27686_28_gram2744_run : box27686_28_gram2740_right.bind (run row27686Orientation.signs 17 0x63727653637221308493807397537653914363725031327032a787a3a37153717031) = box27686_28_gram2744_run0 :=
  box27686_28_gram2744_run0_eq

private def box27686_28_gram2744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2744_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2744_left : Option (Grid 12) := box27686_28_gram2744_leftRows.map Grid.ofRows
private theorem box27686_28_gram2744_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2744_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2744_left := by decide +kernel

private def box27686_28_gram2744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2744_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2744_right : Option (Grid 12) := box27686_28_gram2744_rightRows.map Grid.ofRows
private theorem box27686_28_gram2744_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2744_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2744_right := by decide +kernel

private def box27686_28_gram2745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2744_left.bind (run row27686Orientation.signs 32 0x81628132826121a086b996b8967586756175978385738273984387a19571a051974150318621762184a082a021a0327061a58193a65376539843954391438043635252a195715371a2717051403184a021a043a787a3a2735273a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2745_run0 : Option (Grid 12) := box27686_28_gram2745_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2745_run0_eq : (box27686_28_gram2744_left.bind (run row27686Orientation.signs 32 0x81628132826121a086b996b8967586756175978385738273984387a19571a051974150318621762184a082a021a0327061a58193a65376539843954391438043635252a195715371a2717051403184a021a043a787a3a2735273a07375a154a1a471a371a051)) = box27686_28_gram2745_run0 := by decide +kernel

private def box27686_28_gram2745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2745_run0.bind (run row27686Orientation.signs 19 0x81628132826121a086b996b8967586756175978385738273984387a19571a051974150318621))).map Grid.toRows)
private def box27686_28_gram2745_run32 : Option (Grid 12) := box27686_28_gram2745_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2745_run32_eq : (box27686_28_gram2745_run0.bind (run row27686Orientation.signs 19 0x81628132826121a086b996b8967586756175978385738273984387a19571a051974150318621)) = box27686_28_gram2745_run32 := by decide +kernel

private theorem box27686_28_gram2745_run : box27686_28_gram2744_left.bind (run row27686Orientation.signs 51 0x81628132826121a086b996b8967586756175978385738273984387a19571a051974150318621762184a082a021a0327061a58193a65376539843954391438043635252a195715371a2717051403184a021a043a787a3a2735273a07375a154a1a471a371a051) = box27686_28_gram2745_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81628132826121a086b996b8967586756175978385738273984387a19571a051974150318621762184a082a021a0327061a58193a65376539843954391438043635252a195715371a2717051403184a021a043a787a3a2735273a07375a154a1a471a371a051 box27686_28_gram2745_run0_eq (box27686_28_gram2745_run32_eq)

def box27686_28_gram2745 : Tree 12 := .close 51 0x81628132826121a086b996b8967586756175978385738273984387a19571a051974150318621762184a082a021a0327061a58193a65376539843954391438043635252a195715371a2717051403184a021a043a787a3a2735273a07375a154a1a471a371a051
private theorem box27686_28_gram2745_checked : box27686_28_gram2745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2744_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2745_run (by decide +kernel)

private def box27686_28_gram2746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2744_right.bind (run row27686Orientation.signs 32 0x816281328261213086b996b8967561759843957197418621762184a082a03270974061a5819382738073a6539843954391439043635252a195715371a2717051403184a0213043a732a787a3a2735273a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_28_gram2746_run0 : Option (Grid 12) := box27686_28_gram2746_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2746_run0_eq : (box27686_28_gram2744_right.bind (run row27686Orientation.signs 32 0x816281328261213086b996b8967561759843957197418621762184a082a03270974061a5819382738073a6539843954391439043635252a195715371a2717051403184a0213043a732a787a3a2735273a07375a154a1a471a371a051)) = box27686_28_gram2746_run0 := by decide +kernel

private def box27686_28_gram2746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2746_run0.bind (run row27686Orientation.signs 14 0x816281328261213086b996b8967561759843957197418621762184a0))).map Grid.toRows)
private def box27686_28_gram2746_run32 : Option (Grid 12) := box27686_28_gram2746_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2746_run32_eq : (box27686_28_gram2746_run0.bind (run row27686Orientation.signs 14 0x816281328261213086b996b8967561759843957197418621762184a0)) = box27686_28_gram2746_run32 := by decide +kernel

private theorem box27686_28_gram2746_run : box27686_28_gram2744_right.bind (run row27686Orientation.signs 46 0x816281328261213086b996b8967561759843957197418621762184a082a03270974061a5819382738073a6539843954391439043635252a195715371a2717051403184a0213043a732a787a3a2735273a07375a154a1a471a371a051) = box27686_28_gram2746_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x816281328261213086b996b8967561759843957197418621762184a082a03270974061a5819382738073a6539843954391439043635252a195715371a2717051403184a0213043a732a787a3a2735273a07375a154a1a471a371a051 box27686_28_gram2746_run0_eq (box27686_28_gram2746_run32_eq)

def box27686_28_gram2746 : Tree 12 := .close 46 0x816281328261213086b996b8967561759843957197418621762184a082a03270974061a5819382738073a6539843954391439043635252a195715371a2717051403184a0213043a732a787a3a2735273a07375a154a1a471a371a051
private theorem box27686_28_gram2746_checked : box27686_28_gram2746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2744_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2746_run (by decide +kernel)

def box27686_28_gram2744 : Tree 12 := .split 17 0x63727653637221308493807397537653914363725031327032a787a3a37153717031 1 10 (124597981196696) box27686_28_gram2745 box27686_28_gram2746
private theorem box27686_28_gram2744_checked : box27686_28_gram2744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2740_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2744_run box27686_28_gram2744_left_eq box27686_28_gram2744_right_eq box27686_28_gram2745_checked box27686_28_gram2746_checked

def box27686_28_gram2740 : Tree 12 := .split 13 0x984084a0a0518073403184a743a787a3a07375a1a471a3717031 3 7 (97407459372753) box27686_28_gram2741 box27686_28_gram2744
private theorem box27686_28_gram2740_checked : box27686_28_gram2740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2736_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2740_run box27686_28_gram2740_left_eq box27686_28_gram2740_right_eq box27686_28_gram2741_checked box27686_28_gram2744_checked

def box27686_28_gram2736 : Tree 12 := .split 2 0x50737051 1 7 (-62104447762052) box27686_28_gram2737 box27686_28_gram2740
private theorem box27686_28_gram2736_checked : box27686_28_gram2736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2735_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2736_run box27686_28_gram2736_left_eq box27686_28_gram2736_right_eq box27686_28_gram2737_checked box27686_28_gram2740_checked

private def box27686_28_gram2747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2735_right.bind (run row27686Orientation.signs 3 0x507353717051))).map Grid.toRows)
private def box27686_28_gram2747_run0 : Option (Grid 12) := box27686_28_gram2747_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2747_run0_eq : (box27686_28_gram2735_right.bind (run row27686Orientation.signs 3 0x507353717051)) = box27686_28_gram2747_run0 := by decide +kernel

private theorem box27686_28_gram2747_run : box27686_28_gram2735_right.bind (run row27686Orientation.signs 3 0x507353717051) = box27686_28_gram2747_run0 :=
  box27686_28_gram2747_run0_eq

private def box27686_28_gram2747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2747_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram2747_left : Option (Grid 12) := box27686_28_gram2747_leftRows.map Grid.ofRows
private theorem box27686_28_gram2747_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2747_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram2747_left := by decide +kernel

private def box27686_28_gram2747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2747_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram2747_right : Option (Grid 12) := box27686_28_gram2747_rightRows.map Grid.ofRows
private theorem box27686_28_gram2747_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2747_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram2747_right := by decide +kernel

private def box27686_28_gram2748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2747_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671862182a086b996b898b661a5967598438043a6718621762184a082a086b99675617598438043762184a09840617584938193804395719741762184a09840807376539543914363526152a2715431403184a02130632043a7607587a384935273a3514351a0515031403198a03270a94043a754715371a05170519541a273a0738073507375a1a4715471a371327175317031))).map Grid.toRows)
private def box27686_28_gram2748_run0 : Option (Grid 12) := box27686_28_gram2748_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2748_run0_eq : (box27686_28_gram2747_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671862182a086b996b898b661a5967598438043a6718621762184a082a086b99675617598438043762184a09840617584938193804395719741762184a09840807376539543914363526152a2715431403184a02130632043a7607587a384935273a3514351a0515031403198a03270a94043a754715371a05170519541a273a0738073507375a1a4715471a371327175317031)) = box27686_28_gram2748_run0 := by decide +kernel

private def box27686_28_gram2748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2748_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671862182a086b996b898b661a5967598438043a6718621762184a082a086b99675617598438043762184a09840617584938193804395719741762184a09840807376539543914363526152a2715431403184a0))).map Grid.toRows)
private def box27686_28_gram2748_run32 : Option (Grid 12) := box27686_28_gram2748_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2748_run32_eq : (box27686_28_gram2748_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671862182a086b996b898b661a5967598438043a6718621762184a082a086b99675617598438043762184a09840617584938193804395719741762184a09840807376539543914363526152a2715431403184a0)) = box27686_28_gram2748_run32 := by decide +kernel

private def box27686_28_gram2748_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2748_run32.bind (run row27686Orientation.signs 15 0x63b996b8b39898b663759671862182a086b996b898b661a5967598438043))).map Grid.toRows)
private def box27686_28_gram2748_run64 : Option (Grid 12) := box27686_28_gram2748_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2748_run64_eq : (box27686_28_gram2748_run32.bind (run row27686Orientation.signs 15 0x63b996b8b39898b663759671862182a086b996b898b661a5967598438043)) = box27686_28_gram2748_run64 := by decide +kernel

private theorem box27686_28_gram2748_run : box27686_28_gram2747_left.bind (run row27686Orientation.signs 79 0x63b996b8b39898b663759671862182a086b996b898b661a5967598438043a6718621762184a082a086b99675617598438043762184a09840617584938193804395719741762184a09840807376539543914363526152a2715431403184a02130632043a7607587a384935273a3514351a0515031403198a03270a94043a754715371a05170519541a273a0738073507375a1a4715471a371327175317031) = box27686_28_gram2748_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x63b996b8b39898b663759671862182a086b996b898b661a5967598438043a6718621762184a082a086b99675617598438043762184a09840617584938193804395719741762184a09840807376539543914363526152a2715431403184a02130632043a7607587a384935273a3514351a0515031403198a03270a94043a754715371a05170519541a273a0738073507375a1a4715471a371327175317031 box27686_28_gram2748_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b663759671862182a086b996b898b661a5967598438043a6718621762184a082a086b99675617598438043762184a09840617584938193804395719741762184a09840807376539543914363526152a2715431403184a0 box27686_28_gram2748_run32_eq (box27686_28_gram2748_run64_eq))

def box27686_28_gram2748 : Tree 12 := .close 79 0x63b996b8b39898b663759671862182a086b996b898b661a5967598438043a6718621762184a082a086b99675617598438043762184a09840617584938193804395719741762184a09840807376539543914363526152a2715431403184a02130632043a7607587a384935273a3514351a0515031403198a03270a94043a754715371a05170519541a273a0738073507375a1a4715471a371327175317031
private theorem box27686_28_gram2748_checked : box27686_28_gram2748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2747_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2748_run (by decide +kernel)

private def box27686_28_gram2749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2747_right.bind (run row27686Orientation.signs 13 0x765363723270547153717051503132a775a1a471a37153717031))).map Grid.toRows)
private def box27686_28_gram2749_run0 : Option (Grid 12) := box27686_28_gram2749_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2749_run0_eq : (box27686_28_gram2747_right.bind (run row27686Orientation.signs 13 0x765363723270547153717051503132a775a1a471a37153717031)) = box27686_28_gram2749_run0 := by decide +kernel

private theorem box27686_28_gram2749_run : box27686_28_gram2747_right.bind (run row27686Orientation.signs 13 0x765363723270547153717051503132a775a1a471a37153717031) = box27686_28_gram2749_run0 :=
  box27686_28_gram2749_run0_eq

private def box27686_28_gram2749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2749_run0 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram2749_left : Option (Grid 12) := box27686_28_gram2749_leftRows.map Grid.ofRows
private theorem box27686_28_gram2749_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2749_run0 0 0 3 7 (97407459372753) false = box27686_28_gram2749_left := by decide +kernel

private def box27686_28_gram2749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2749_run0 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram2749_right : Option (Grid 12) := box27686_28_gram2749_rightRows.map Grid.ofRows
private theorem box27686_28_gram2749_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2749_run0 0 0 3 7 (97407459372753) true = box27686_28_gram2749_right := by decide +kernel

private def box27686_28_gram2750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2749_left.bind (run row27686Orientation.signs 32 0x1083817380737082807281628761826186b996b898b661a5a67196718621762186b996b898b661a59675a6718621762186b99675617581937621984061a59571a62184a02130a273827380739753765395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2750_run0 : Option (Grid 12) := box27686_28_gram2750_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2750_run0_eq : (box27686_28_gram2749_left.bind (run row27686Orientation.signs 32 0x1083817380737082807281628761826186b996b898b661a5a67196718621762186b996b898b661a59675a6718621762186b99675617581937621984061a59571a62184a02130a273827380739753765395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270)) = box27686_28_gram2750_run0 := by decide +kernel

private def box27686_28_gram2750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2750_run0.bind (run row27686Orientation.signs 30 0x1083817380737082807281628761826186b996b898b661a5a67196718621762186b996b898b661a59675a6718621762186b996756175819376219840))).map Grid.toRows)
private def box27686_28_gram2750_run32 : Option (Grid 12) := box27686_28_gram2750_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2750_run32_eq : (box27686_28_gram2750_run0.bind (run row27686Orientation.signs 30 0x1083817380737082807281628761826186b996b898b661a5a67196718621762186b996b898b661a59675a6718621762186b996756175819376219840)) = box27686_28_gram2750_run32 := by decide +kernel

private theorem box27686_28_gram2750_run : box27686_28_gram2749_left.bind (run row27686Orientation.signs 62 0x1083817380737082807281628761826186b996b898b661a5a67196718621762186b996b898b661a59675a6718621762186b99675617581937621984061a59571a62184a02130a273827380739753765395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270) = box27686_28_gram2750_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x1083817380737082807281628761826186b996b898b661a5a67196718621762186b996b898b661a59675a6718621762186b99675617581937621984061a59571a62184a02130a273827380739753765395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270 box27686_28_gram2750_run0_eq (box27686_28_gram2750_run32_eq)

def box27686_28_gram2750 : Tree 12 := .close 62 0x1083817380737082807281628761826186b996b898b661a5a67196718621762186b996b898b661a59675a6718621762186b99675617581937621984061a59571a62184a02130a273827380739753765395439143637261529571a051503140313270213084a743a732a787a3527397539143a3715371437170313270
private theorem box27686_28_gram2750_checked : box27686_28_gram2750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2749_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2750_run (by decide +kernel)

private def box27686_28_gram2751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2749_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762186b961a59675a671762182a098406175a271762184a02130807397537653954391436352615252a1a0519541503140313270213084a743a732a787a3a27352736372a37153717031))).map Grid.toRows)
private def box27686_28_gram2751_run0 : Option (Grid 12) := box27686_28_gram2751_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2751_run0_eq : (box27686_28_gram2749_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762186b961a59675a671762182a098406175a271762184a02130807397537653954391436352615252a1a0519541503140313270213084a743a732a787a3a27352736372a37153717031)) = box27686_28_gram2751_run0 := by decide +kernel

private def box27686_28_gram2751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2751_run0.bind (run row27686Orientation.signs 16 0x108381a280a2826186b996b898b661a5a67196718621762186b961a59675a671))).map Grid.toRows)
private def box27686_28_gram2751_run32 : Option (Grid 12) := box27686_28_gram2751_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2751_run32_eq : (box27686_28_gram2751_run0.bind (run row27686Orientation.signs 16 0x108381a280a2826186b996b898b661a5a67196718621762186b961a59675a671)) = box27686_28_gram2751_run32 := by decide +kernel

private theorem box27686_28_gram2751_run : box27686_28_gram2749_right.bind (run row27686Orientation.signs 48 0x108381a280a2826186b996b898b661a5a67196718621762186b961a59675a671762182a098406175a271762184a02130807397537653954391436352615252a1a0519541503140313270213084a743a732a787a3a27352736372a37153717031) = box27686_28_gram2751_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x108381a280a2826186b996b898b661a5a67196718621762186b961a59675a671762182a098406175a271762184a02130807397537653954391436352615252a1a0519541503140313270213084a743a732a787a3a27352736372a37153717031 box27686_28_gram2751_run0_eq (box27686_28_gram2751_run32_eq)

def box27686_28_gram2751 : Tree 12 := .close 48 0x108381a280a2826186b996b898b661a5a67196718621762186b961a59675a671762182a098406175a271762184a02130807397537653954391436352615252a1a0519541503140313270213084a743a732a787a3a27352736372a37153717031
private theorem box27686_28_gram2751_checked : box27686_28_gram2751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2749_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2751_run (by decide +kernel)

def box27686_28_gram2749 : Tree 12 := .split 13 0x765363723270547153717051503132a775a1a471a37153717031 3 7 (97407459372753) box27686_28_gram2750 box27686_28_gram2751
private theorem box27686_28_gram2749_checked : box27686_28_gram2749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2747_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2749_run box27686_28_gram2749_left_eq box27686_28_gram2749_right_eq box27686_28_gram2750_checked box27686_28_gram2751_checked

def box27686_28_gram2747 : Tree 12 := .split 3 0x507353717051 1 7 (-62104447762052) box27686_28_gram2748 box27686_28_gram2749
private theorem box27686_28_gram2747_checked : box27686_28_gram2747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2735_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2747_run box27686_28_gram2747_left_eq box27686_28_gram2747_right_eq box27686_28_gram2748_checked box27686_28_gram2749_checked

def box27686_28_gram2735 : Tree 12 := .split 3 0x954154314371 1 10 (130234429369519) box27686_28_gram2736 box27686_28_gram2747
theorem box27686_28_gram2735_checked : box27686_28_gram2735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2734_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2735_run box27686_28_gram2735_left_eq box27686_28_gram2735_right_eq box27686_28_gram2736_checked box27686_28_gram2747_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
