module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram810_run : box27686_29_gram802_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram802_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram802_right

private def box27686_29_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram802_right 0 0 1 7 (-85577842500924) false).map Grid.toRows)
private def box27686_29_gram810_left : Option (Grid 12) := box27686_29_gram810_leftRows.map Grid.ofRows
private theorem box27686_29_gram810_left_eq : splitChild? row27686Orientation.signs box27686_29_gram802_right 0 0 1 7 (-85577842500924) false = box27686_29_gram810_left := by decide +kernel

private def box27686_29_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram802_right 0 0 1 7 (-85577842500924) true).map Grid.toRows)
private def box27686_29_gram810_right : Option (Grid 12) := box27686_29_gram810_rightRows.map Grid.ofRows
private theorem box27686_29_gram810_right_eq : splitChild? row27686Orientation.signs box27686_29_gram802_right 0 0 1 7 (-85577842500924) true = box27686_29_gram810_right := by decide +kernel

private def box27686_29_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram810_left.bind (run row27686Orientation.signs 16 0x63206052a9405273847150314031327084a787a3a073a471a371537143717031))).map Grid.toRows)
private def box27686_29_gram811_run0 : Option (Grid 12) := box27686_29_gram811_run0Rows.map Grid.ofRows
private theorem box27686_29_gram811_run0_eq : (box27686_29_gram810_left.bind (run row27686Orientation.signs 16 0x63206052a9405273847150314031327084a787a3a073a471a371537143717031)) = box27686_29_gram811_run0 := by decide +kernel

private theorem box27686_29_gram811_run : box27686_29_gram810_left.bind (run row27686Orientation.signs 16 0x63206052a9405273847150314031327084a787a3a073a471a371537143717031) = box27686_29_gram811_run0 :=
  box27686_29_gram811_run0_eq

private def box27686_29_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram811_run0 0 0 1 10 (152048157180319) false).map Grid.toRows)
private def box27686_29_gram811_left : Option (Grid 12) := box27686_29_gram811_leftRows.map Grid.ofRows
private theorem box27686_29_gram811_left_eq : splitChild? row27686Orientation.signs box27686_29_gram811_run0 0 0 1 10 (152048157180319) false = box27686_29_gram811_left := by decide +kernel

private def box27686_29_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram811_run0 0 0 1 10 (152048157180319) true).map Grid.toRows)
private def box27686_29_gram811_right : Option (Grid 12) := box27686_29_gram811_rightRows.map Grid.ofRows
private theorem box27686_29_gram811_right_eq : splitChild? row27686Orientation.signs box27686_29_gram811_run0 0 0 1 10 (152048157180319) true = box27686_29_gram811_right := by decide +kernel

private def box27686_29_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram811_left.bind (run row27686Orientation.signs 8 0xa341a940984090a380a375a1a471a031))).map Grid.toRows)
private def box27686_29_gram812_run0 : Option (Grid 12) := box27686_29_gram812_run0Rows.map Grid.ofRows
private theorem box27686_29_gram812_run0_eq : (box27686_29_gram811_left.bind (run row27686Orientation.signs 8 0xa341a940984090a380a375a1a471a031)) = box27686_29_gram812_run0 := by decide +kernel

private theorem box27686_29_gram812_run : box27686_29_gram811_left.bind (run row27686Orientation.signs 8 0xa341a940984090a380a375a1a471a031) = box27686_29_gram812_run0 :=
  box27686_29_gram812_run0_eq

private def box27686_29_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram812_run0 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram812_left : Option (Grid 12) := box27686_29_gram812_leftRows.map Grid.ofRows
private theorem box27686_29_gram812_left_eq : splitChild? row27686Orientation.signs box27686_29_gram812_run0 0 0 3 7 (-7985284099849) false = box27686_29_gram812_left := by decide +kernel

private def box27686_29_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram812_run0 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram812_right : Option (Grid 12) := box27686_29_gram812_rightRows.map Grid.ofRows
private theorem box27686_29_gram812_right_eq : splitChild? row27686Orientation.signs box27686_29_gram812_run0 0 0 3 7 (-7985284099849) true = box27686_29_gram812_right := by decide +kernel

private def box27686_29_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram812_left.bind (run row27686Orientation.signs 32 0xa675827352736052763232a061a5a2738173a653635287a132a0a94090a39873a273527332a0a9409740a2735371a031503140313270984097a387a375a390a380a38493a0739143a371537143717031))).map Grid.toRows)
private def box27686_29_gram813_run0 : Option (Grid 12) := box27686_29_gram813_run0Rows.map Grid.ofRows
private theorem box27686_29_gram813_run0_eq : (box27686_29_gram812_left.bind (run row27686Orientation.signs 32 0xa675827352736052763232a061a5a2738173a653635287a132a0a94090a39873a273527332a0a9409740a2735371a031503140313270984097a387a375a390a380a38493a0739143a371537143717031)) = box27686_29_gram813_run0 := by decide +kernel

private def box27686_29_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram813_run0.bind (run row27686Orientation.signs 8 0xa675827352736052763232a061a5a273))).map Grid.toRows)
private def box27686_29_gram813_run32 : Option (Grid 12) := box27686_29_gram813_run32Rows.map Grid.ofRows
private theorem box27686_29_gram813_run32_eq : (box27686_29_gram813_run0.bind (run row27686Orientation.signs 8 0xa675827352736052763232a061a5a273)) = box27686_29_gram813_run32 := by decide +kernel

private theorem box27686_29_gram813_run : box27686_29_gram812_left.bind (run row27686Orientation.signs 40 0xa675827352736052763232a061a5a2738173a653635287a132a0a94090a39873a273527332a0a9409740a2735371a031503140313270984097a387a375a390a380a38493a0739143a371537143717031) = box27686_29_gram813_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa675827352736052763232a061a5a2738173a653635287a132a0a94090a39873a273527332a0a9409740a2735371a031503140313270984097a387a375a390a380a38493a0739143a371537143717031 box27686_29_gram813_run0_eq (box27686_29_gram813_run32_eq)

private def box27686_29_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram813_run32 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram813_left : Option (Grid 12) := box27686_29_gram813_leftRows.map Grid.ofRows
private theorem box27686_29_gram813_left_eq : splitChild? row27686Orientation.signs box27686_29_gram813_run32 0 0 1 7 (-91202914284632) false = box27686_29_gram813_left := by decide +kernel

private def box27686_29_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram813_run32 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram813_right : Option (Grid 12) := box27686_29_gram813_rightRows.map Grid.ofRows
private theorem box27686_29_gram813_right_eq : splitChild? row27686Orientation.signs box27686_29_gram813_run32 0 0 1 7 (-91202914284632) true = box27686_29_gram813_right := by decide +kernel

private def box27686_29_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram813_left.bind (run row27686Orientation.signs 32 0x9562965295719740914096b8529692a390a398739673a273527376539562635276324031862192a03270a940974086b987a396a375a392a352738173217395439143635275a1a4715471a37163715371437170319610))).map Grid.toRows)
private def box27686_29_gram814_run0 : Option (Grid 12) := box27686_29_gram814_run0Rows.map Grid.ofRows
private theorem box27686_29_gram814_run0_eq : (box27686_29_gram813_left.bind (run row27686Orientation.signs 32 0x9562965295719740914096b8529692a390a398739673a273527376539562635276324031862192a03270a940974086b987a396a375a392a352738173217395439143635275a1a4715471a37163715371437170319610)) = box27686_29_gram814_run0 := by decide +kernel

private def box27686_29_gram814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram814_run0.bind (run row27686Orientation.signs 11 0x9562965295719740914096b8529692a390a398739673))).map Grid.toRows)
private def box27686_29_gram814_run32 : Option (Grid 12) := box27686_29_gram814_run32Rows.map Grid.ofRows
private theorem box27686_29_gram814_run32_eq : (box27686_29_gram814_run0.bind (run row27686Orientation.signs 11 0x9562965295719740914096b8529692a390a398739673)) = box27686_29_gram814_run32 := by decide +kernel

private theorem box27686_29_gram814_run : box27686_29_gram813_left.bind (run row27686Orientation.signs 43 0x9562965295719740914096b8529692a390a398739673a273527376539562635276324031862192a03270a940974086b987a396a375a392a352738173217395439143635275a1a4715471a37163715371437170319610) = box27686_29_gram814_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x9562965295719740914096b8529692a390a398739673a273527376539562635276324031862192a03270a940974086b987a396a375a392a352738173217395439143635275a1a4715471a37163715371437170319610 box27686_29_gram814_run0_eq (box27686_29_gram814_run32_eq)

def box27686_29_gram814 : Tree 12 := .close 43 0x9562965295719740914096b8529692a390a398739673a273527376539562635276324031862192a03270a940974086b987a396a375a392a352738173217395439143635275a1a4715471a37163715371437170319610
private theorem box27686_29_gram814_checked : box27686_29_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram813_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram814_run (by decide +kernel)

private def box27686_29_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram813_right.bind (run row27686Orientation.signs 32 0x976176216190974060a996b898b661a5a67596a375a390a3a69398732173635260527632537150314031862132a0a940974086b961a5a67587a396a375a390a3a273527381732173a0735073a65376539143635287a175a1a471a37163715371437170319610))).map Grid.toRows)
private def box27686_29_gram815_run0 : Option (Grid 12) := box27686_29_gram815_run0Rows.map Grid.ofRows
private theorem box27686_29_gram815_run0_eq : (box27686_29_gram813_right.bind (run row27686Orientation.signs 32 0x976176216190974060a996b898b661a5a67596a375a390a3a69398732173635260527632537150314031862132a0a940974086b961a5a67587a396a375a390a3a273527381732173a0735073a65376539143635287a175a1a471a37163715371437170319610)) = box27686_29_gram815_run0 := by decide +kernel

private def box27686_29_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram815_run0.bind (run row27686Orientation.signs 19 0x976176216190974060a996b898b661a5a67596a375a390a3a693987321736352605276325371))).map Grid.toRows)
private def box27686_29_gram815_run32 : Option (Grid 12) := box27686_29_gram815_run32Rows.map Grid.ofRows
private theorem box27686_29_gram815_run32_eq : (box27686_29_gram815_run0.bind (run row27686Orientation.signs 19 0x976176216190974060a996b898b661a5a67596a375a390a3a693987321736352605276325371)) = box27686_29_gram815_run32 := by decide +kernel

private theorem box27686_29_gram815_run : box27686_29_gram813_right.bind (run row27686Orientation.signs 51 0x976176216190974060a996b898b661a5a67596a375a390a3a69398732173635260527632537150314031862132a0a940974086b961a5a67587a396a375a390a3a273527381732173a0735073a65376539143635287a175a1a471a37163715371437170319610) = box27686_29_gram815_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x976176216190974060a996b898b661a5a67596a375a390a3a69398732173635260527632537150314031862132a0a940974086b961a5a67587a396a375a390a3a273527381732173a0735073a65376539143635287a175a1a471a37163715371437170319610 box27686_29_gram815_run0_eq (box27686_29_gram815_run32_eq)

def box27686_29_gram815 : Tree 12 := .close 51 0x976176216190974060a996b898b661a5a67596a375a390a3a69398732173635260527632537150314031862132a0a940974086b961a5a67587a396a375a390a3a273527381732173a0735073a65376539143635287a175a1a471a37163715371437170319610
private theorem box27686_29_gram815_checked : box27686_29_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram813_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram815_run (by decide +kernel)

def box27686_29_gram813 : Tree 12 := .split 40 0xa675827352736052763232a061a5a2738173a653635287a132a0a94090a39873a273527332a0a9409740a2735371a031503140313270984097a387a375a390a380a38493a0739143a371537143717031 1 7 (-91202914284632) box27686_29_gram814 box27686_29_gram815
private theorem box27686_29_gram813_checked : box27686_29_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram812_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram813_run box27686_29_gram813_left_eq box27686_29_gram813_right_eq box27686_29_gram814_checked box27686_29_gram815_checked

private def box27686_29_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram812_right.bind (run row27686Orientation.signs 32 0xa940817376539140a6757632637161a590a39873a653635260529740827352735371a05140313270a940984097a387a375a38493a073807350739143537143717031))).map Grid.toRows)
private def box27686_29_gram816_run0 : Option (Grid 12) := box27686_29_gram816_run0Rows.map Grid.ofRows
private theorem box27686_29_gram816_run0_eq : (box27686_29_gram812_right.bind (run row27686Orientation.signs 32 0xa940817376539140a6757632637161a590a39873a653635260529740827352735371a05140313270a940984097a387a375a38493a073807350739143537143717031)) = box27686_29_gram816_run0 := by decide +kernel

private def box27686_29_gram816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram816_run0.bind (run row27686Orientation.signs 1 0xa940))).map Grid.toRows)
private def box27686_29_gram816_run32 : Option (Grid 12) := box27686_29_gram816_run32Rows.map Grid.ofRows
private theorem box27686_29_gram816_run32_eq : (box27686_29_gram816_run0.bind (run row27686Orientation.signs 1 0xa940)) = box27686_29_gram816_run32 := by decide +kernel

private theorem box27686_29_gram816_run : box27686_29_gram812_right.bind (run row27686Orientation.signs 33 0xa940817376539140a6757632637161a590a39873a653635260529740827352735371a05140313270a940984097a387a375a38493a073807350739143537143717031) = box27686_29_gram816_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa940817376539140a6757632637161a590a39873a653635260529740827352735371a05140313270a940984097a387a375a38493a073807350739143537143717031 box27686_29_gram816_run0_eq (box27686_29_gram816_run32_eq)

private def box27686_29_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram816_run32 0 0 1 7 (-91202914284632) false).map Grid.toRows)
private def box27686_29_gram816_left : Option (Grid 12) := box27686_29_gram816_leftRows.map Grid.ofRows
private theorem box27686_29_gram816_left_eq : splitChild? row27686Orientation.signs box27686_29_gram816_run32 0 0 1 7 (-91202914284632) false = box27686_29_gram816_left := by decide +kernel

private def box27686_29_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram816_run32 0 0 1 7 (-91202914284632) true).map Grid.toRows)
private def box27686_29_gram816_right : Option (Grid 12) := box27686_29_gram816_rightRows.map Grid.ofRows
private theorem box27686_29_gram816_right_eq : splitChild? row27686Orientation.signs box27686_29_gram816_run32 0 0 1 7 (-91202914284632) true = box27686_29_gram816_right := by decide +kernel

private def box27686_29_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram816_left.bind (run row27686Orientation.signs 32 0x9754549397539562965275325471529675a392a39673a2735273765395626352763295715371962192a03270a9409740961075a390a3a27352732173a0739143a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram817_run0 : Option (Grid 12) := box27686_29_gram817_run0Rows.map Grid.ofRows
private theorem box27686_29_gram817_run0_eq : (box27686_29_gram816_left.bind (run row27686Orientation.signs 32 0x9754549397539562965275325471529675a392a39673a2735273765395626352763295715371962192a03270a9409740961075a390a3a27352732173a0739143a471a3716371537143717031)) = box27686_29_gram817_run0 := by decide +kernel

private def box27686_29_gram817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram817_run0.bind (run row27686Orientation.signs 6 0x975454939753956296527532))).map Grid.toRows)
private def box27686_29_gram817_run32 : Option (Grid 12) := box27686_29_gram817_run32Rows.map Grid.ofRows
private theorem box27686_29_gram817_run32_eq : (box27686_29_gram817_run0.bind (run row27686Orientation.signs 6 0x975454939753956296527532)) = box27686_29_gram817_run32 := by decide +kernel

private theorem box27686_29_gram817_run : box27686_29_gram816_left.bind (run row27686Orientation.signs 38 0x9754549397539562965275325471529675a392a39673a2735273765395626352763295715371962192a03270a9409740961075a390a3a27352732173a0739143a471a3716371537143717031) = box27686_29_gram817_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x9754549397539562965275325471529675a392a39673a2735273765395626352763295715371962192a03270a9409740961075a390a3a27352732173a0739143a471a3716371537143717031 box27686_29_gram817_run0_eq (box27686_29_gram817_run32_eq)

def box27686_29_gram817 : Tree 12 := .close 38 0x9754549397539562965275325471529675a392a39673a2735273765395626352763295715371962192a03270a9409740961075a390a3a27352732173a0739143a471a3716371537143717031
private theorem box27686_29_gram817_checked : box27686_29_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram816_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram817_run (by decide +kernel)

private def box27686_29_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram816_right.bind (run row27686Orientation.signs 32 0x97545493975395629652957192a0a9409740914096b875a392a390a39873a273527395625471537140319621862192a03270a940974086b961a587a396a375a390a3a273527381732173a073a6539143635287a175a19671a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram818_run0 : Option (Grid 12) := box27686_29_gram818_run0Rows.map Grid.ofRows
private theorem box27686_29_gram818_run0_eq : (box27686_29_gram816_right.bind (run row27686Orientation.signs 32 0x97545493975395629652957192a0a9409740914096b875a392a390a39873a273527395625471537140319621862192a03270a940974086b961a587a396a375a390a3a273527381732173a073a6539143635287a175a19671a471a3716371537143717031)) = box27686_29_gram818_run0 := by decide +kernel

private def box27686_29_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram818_run0.bind (run row27686Orientation.signs 18 0x97545493975395629652957192a0a9409740914096b875a392a390a39873a27352739562))).map Grid.toRows)
private def box27686_29_gram818_run32 : Option (Grid 12) := box27686_29_gram818_run32Rows.map Grid.ofRows
private theorem box27686_29_gram818_run32_eq : (box27686_29_gram818_run0.bind (run row27686Orientation.signs 18 0x97545493975395629652957192a0a9409740914096b875a392a390a39873a27352739562)) = box27686_29_gram818_run32 := by decide +kernel

private theorem box27686_29_gram818_run : box27686_29_gram816_right.bind (run row27686Orientation.signs 50 0x97545493975395629652957192a0a9409740914096b875a392a390a39873a273527395625471537140319621862192a03270a940974086b961a587a396a375a390a3a273527381732173a073a6539143635287a175a19671a471a3716371537143717031) = box27686_29_gram818_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x97545493975395629652957192a0a9409740914096b875a392a390a39873a273527395625471537140319621862192a03270a940974086b961a587a396a375a390a3a273527381732173a073a6539143635287a175a19671a471a3716371537143717031 box27686_29_gram818_run0_eq (box27686_29_gram818_run32_eq)

def box27686_29_gram818 : Tree 12 := .close 50 0x97545493975395629652957192a0a9409740914096b875a392a390a39873a273527395625471537140319621862192a03270a940974086b961a587a396a375a390a3a273527381732173a073a6539143635287a175a19671a471a3716371537143717031
private theorem box27686_29_gram818_checked : box27686_29_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram816_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram818_run (by decide +kernel)

def box27686_29_gram816 : Tree 12 := .split 33 0xa940817376539140a6757632637161a590a39873a653635260529740827352735371a05140313270a940984097a387a375a38493a073807350739143537143717031 1 7 (-91202914284632) box27686_29_gram817 box27686_29_gram818
private theorem box27686_29_gram816_checked : box27686_29_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram812_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram816_run box27686_29_gram816_left_eq box27686_29_gram816_right_eq box27686_29_gram817_checked box27686_29_gram818_checked

def box27686_29_gram812 : Tree 12 := .split 8 0xa341a940984090a380a375a1a471a031 3 7 (-7985284099849) box27686_29_gram813 box27686_29_gram816
private theorem box27686_29_gram812_checked : box27686_29_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram811_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram812_run box27686_29_gram812_left_eq box27686_29_gram812_right_eq box27686_29_gram813_checked box27686_29_gram816_checked

private def box27686_29_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram811_right.bind (run row27686Orientation.signs 32 0x9560961060a996b898b661a5917490a3a9539753a65395629652635260525031a621862192a032a0a9409840954086b961a596a392a321a390a380a350a3a273827352732173a65395626352847154715371a341a031632196a092a032a0a9409840a67587a375a392a381a321a390a380a38493a27352732173a0738073a6536352605287a175a1a471847153714371a341a031703132a0a940984087a381a371a390a380a3a273527375a180a1a471a371a031))).map Grid.toRows)
private def box27686_29_gram819_run0 : Option (Grid 12) := box27686_29_gram819_run0Rows.map Grid.ofRows
private theorem box27686_29_gram819_run0_eq : (box27686_29_gram811_right.bind (run row27686Orientation.signs 32 0x9560961060a996b898b661a5917490a3a9539753a65395629652635260525031a621862192a032a0a9409840954086b961a596a392a321a390a380a350a3a273827352732173a65395626352847154715371a341a031632196a092a032a0a9409840a67587a375a392a381a321a390a380a38493a27352732173a0738073a6536352605287a175a1a471847153714371a341a031703132a0a940984087a381a371a390a380a3a273527375a180a1a471a371a031)) = box27686_29_gram819_run0 := by decide +kernel

private def box27686_29_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram819_run0.bind (run row27686Orientation.signs 32 0x9560961060a996b898b661a5917490a3a9539753a65395629652635260525031a621862192a032a0a9409840954086b961a596a392a321a390a380a350a3a273827352732173a65395626352847154715371a341a031632196a092a032a0a9409840a67587a375a392a381a321a390a380a38493))).map Grid.toRows)
private def box27686_29_gram819_run32 : Option (Grid 12) := box27686_29_gram819_run32Rows.map Grid.ofRows
private theorem box27686_29_gram819_run32_eq : (box27686_29_gram819_run0.bind (run row27686Orientation.signs 32 0x9560961060a996b898b661a5917490a3a9539753a65395629652635260525031a621862192a032a0a9409840954086b961a596a392a321a390a380a350a3a273827352732173a65395626352847154715371a341a031632196a092a032a0a9409840a67587a375a392a381a321a390a380a38493)) = box27686_29_gram819_run32 := by decide +kernel

private def box27686_29_gram819_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram819_run32.bind (run row27686Orientation.signs 26 0x9560961060a996b898b661a5917490a3a9539753a65395629652635260525031a621862192a032a0a9409840954086b961a596a3))).map Grid.toRows)
private def box27686_29_gram819_run64 : Option (Grid 12) := box27686_29_gram819_run64Rows.map Grid.ofRows
private theorem box27686_29_gram819_run64_eq : (box27686_29_gram819_run32.bind (run row27686Orientation.signs 26 0x9560961060a996b898b661a5917490a3a9539753a65395629652635260525031a621862192a032a0a9409840954086b961a596a3)) = box27686_29_gram819_run64 := by decide +kernel

private theorem box27686_29_gram819_run : box27686_29_gram811_right.bind (run row27686Orientation.signs 90 0x9560961060a996b898b661a5917490a3a9539753a65395629652635260525031a621862192a032a0a9409840954086b961a596a392a321a390a380a350a3a273827352732173a65395626352847154715371a341a031632196a092a032a0a9409840a67587a375a392a381a321a390a380a38493a27352732173a0738073a6536352605287a175a1a471847153714371a341a031703132a0a940984087a381a371a390a380a3a273527375a180a1a471a371a031) = box27686_29_gram819_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x9560961060a996b898b661a5917490a3a9539753a65395629652635260525031a621862192a032a0a9409840954086b961a596a392a321a390a380a350a3a273827352732173a65395626352847154715371a341a031632196a092a032a0a9409840a67587a375a392a381a321a390a380a38493a27352732173a0738073a6536352605287a175a1a471847153714371a341a031703132a0a940984087a381a371a390a380a3a273527375a180a1a471a371a031 box27686_29_gram819_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x9560961060a996b898b661a5917490a3a9539753a65395629652635260525031a621862192a032a0a9409840954086b961a596a392a321a390a380a350a3a273827352732173a65395626352847154715371a341a031632196a092a032a0a9409840a67587a375a392a381a321a390a380a38493 box27686_29_gram819_run32_eq (box27686_29_gram819_run64_eq))

def box27686_29_gram819 : Tree 12 := .close 90 0x9560961060a996b898b661a5917490a3a9539753a65395629652635260525031a621862192a032a0a9409840954086b961a596a392a321a390a380a350a3a273827352732173a65395626352847154715371a341a031632196a092a032a0a9409840a67587a375a392a381a321a390a380a38493a27352732173a0738073a6536352605287a175a1a471847153714371a341a031703132a0a940984087a381a371a390a380a3a273527375a180a1a471a371a031
private theorem box27686_29_gram819_checked : box27686_29_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram811_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram819_run (by decide +kernel)

def box27686_29_gram811 : Tree 12 := .split 16 0x63206052a9405273847150314031327084a787a3a073a471a371537143717031 1 10 (152048157180319) box27686_29_gram812 box27686_29_gram819
private theorem box27686_29_gram811_checked : box27686_29_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram810_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram811_run box27686_29_gram811_left_eq box27686_29_gram811_right_eq box27686_29_gram812_checked box27686_29_gram819_checked

private def box27686_29_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram810_right.bind (run row27686Orientation.signs 28 0xa273605232a0a94090a38493a27332a0a9406320a2735273a471847154715371a03150314031327087a375a3a173a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram820_run0 : Option (Grid 12) := box27686_29_gram820_run0Rows.map Grid.ofRows
private theorem box27686_29_gram820_run0_eq : (box27686_29_gram810_right.bind (run row27686Orientation.signs 28 0xa273605232a0a94090a38493a27332a0a9406320a2735273a471847154715371a03150314031327087a375a3a173a073a371537143717031)) = box27686_29_gram820_run0 := by decide +kernel

private theorem box27686_29_gram820_run : box27686_29_gram810_right.bind (run row27686Orientation.signs 28 0xa273605232a0a94090a38493a27332a0a9406320a2735273a471847154715371a03150314031327087a375a3a173a073a371537143717031) = box27686_29_gram820_run0 :=
  box27686_29_gram820_run0_eq

private def box27686_29_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram820_run0 0 0 1 10 (149981016342984) false).map Grid.toRows)
private def box27686_29_gram820_left : Option (Grid 12) := box27686_29_gram820_leftRows.map Grid.ofRows
private theorem box27686_29_gram820_left_eq : splitChild? row27686Orientation.signs box27686_29_gram820_run0 0 0 1 10 (149981016342984) false = box27686_29_gram820_left := by decide +kernel

private def box27686_29_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram820_run0 0 0 1 10 (149981016342984) true).map Grid.toRows)
private def box27686_29_gram820_right : Option (Grid 12) := box27686_29_gram820_rightRows.map Grid.ofRows
private theorem box27686_29_gram820_right_eq : splitChild? row27686Orientation.signs box27686_29_gram820_run0 0 0 1 10 (149981016342984) true = box27686_29_gram820_right := by decide +kernel

private def box27686_29_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram820_left.bind (run row27686Orientation.signs 32 0x86b998b6984086b998b6849386b998b6956296528621984086b961a5a6539562965263529562965292a38493827352732173956292a032a0a9409840954092a390a38493a273527332a0a940984097a390a3a273817387a1847132a0a94096a390a38493a273817380735073a65363525471705196a032a0a9409840a67590a380a35273507387a175a1a4716371a031))).map Grid.toRows)
private def box27686_29_gram821_run0 : Option (Grid 12) := box27686_29_gram821_run0Rows.map Grid.ofRows
private theorem box27686_29_gram821_run0_eq : (box27686_29_gram820_left.bind (run row27686Orientation.signs 32 0x86b998b6984086b998b6849386b998b6956296528621984086b961a5a6539562965263529562965292a38493827352732173956292a032a0a9409840954092a390a38493a273527332a0a940984097a390a3a273817387a1847132a0a94096a390a38493a273817380735073a65363525471705196a032a0a9409840a67590a380a35273507387a175a1a4716371a031)) = box27686_29_gram821_run0 := by decide +kernel

private def box27686_29_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram821_run0.bind (run row27686Orientation.signs 32 0x86b998b6984086b998b6849386b998b6956296528621984086b961a5a6539562965263529562965292a38493827352732173956292a032a0a9409840954092a390a38493a273527332a0a940984097a3))).map Grid.toRows)
private def box27686_29_gram821_run32 : Option (Grid 12) := box27686_29_gram821_run32Rows.map Grid.ofRows
private theorem box27686_29_gram821_run32_eq : (box27686_29_gram821_run0.bind (run row27686Orientation.signs 32 0x86b998b6984086b998b6849386b998b6956296528621984086b961a5a6539562965263529562965292a38493827352732173956292a032a0a9409840954092a390a38493a273527332a0a940984097a3)) = box27686_29_gram821_run32 := by decide +kernel

private def box27686_29_gram821_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram821_run32.bind (run row27686Orientation.signs 8 0x86b998b6984086b998b6849386b998b6))).map Grid.toRows)
private def box27686_29_gram821_run64 : Option (Grid 12) := box27686_29_gram821_run64Rows.map Grid.ofRows
private theorem box27686_29_gram821_run64_eq : (box27686_29_gram821_run32.bind (run row27686Orientation.signs 8 0x86b998b6984086b998b6849386b998b6)) = box27686_29_gram821_run64 := by decide +kernel

private theorem box27686_29_gram821_run : box27686_29_gram820_left.bind (run row27686Orientation.signs 72 0x86b998b6984086b998b6849386b998b6956296528621984086b961a5a6539562965263529562965292a38493827352732173956292a032a0a9409840954092a390a38493a273527332a0a940984097a390a3a273817387a1847132a0a94096a390a38493a273817380735073a65363525471705196a032a0a9409840a67590a380a35273507387a175a1a4716371a031) = box27686_29_gram821_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x86b998b6984086b998b6849386b998b6956296528621984086b961a5a6539562965263529562965292a38493827352732173956292a032a0a9409840954092a390a38493a273527332a0a940984097a390a3a273817387a1847132a0a94096a390a38493a273817380735073a65363525471705196a032a0a9409840a67590a380a35273507387a175a1a4716371a031 box27686_29_gram821_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x86b998b6984086b998b6849386b998b6956296528621984086b961a5a6539562965263529562965292a38493827352732173956292a032a0a9409840954092a390a38493a273527332a0a940984097a3 box27686_29_gram821_run32_eq (box27686_29_gram821_run64_eq))

private def box27686_29_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram821_run64 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram821_left : Option (Grid 12) := box27686_29_gram821_leftRows.map Grid.ofRows
private theorem box27686_29_gram821_left_eq : splitChild? row27686Orientation.signs box27686_29_gram821_run64 0 0 3 7 (-7985284099849) false = box27686_29_gram821_left := by decide +kernel

private def box27686_29_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram821_run64 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram821_right : Option (Grid 12) := box27686_29_gram821_rightRows.map Grid.ofRows
private theorem box27686_29_gram821_right_eq : splitChild? row27686Orientation.signs box27686_29_gram821_run64 0 0 3 7 (-7985284099849) true = box27686_29_gram821_right := by decide +kernel

private def box27686_29_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram821_left.bind (run row27686Orientation.signs 22 0x5296957492a3a2735273a9539753956296525471537192a032a0a94075a390a3a2735273a073a37153717031))).map Grid.toRows)
private def box27686_29_gram822_run0 : Option (Grid 12) := box27686_29_gram822_run0Rows.map Grid.ofRows
private theorem box27686_29_gram822_run0_eq : (box27686_29_gram821_left.bind (run row27686Orientation.signs 22 0x5296957492a3a2735273a9539753956296525471537192a032a0a94075a390a3a2735273a073a37153717031)) = box27686_29_gram822_run0 := by decide +kernel

private theorem box27686_29_gram822_run : box27686_29_gram821_left.bind (run row27686Orientation.signs 22 0x5296957492a3a2735273a9539753956296525471537192a032a0a94075a390a3a2735273a073a37153717031) = box27686_29_gram822_run0 :=
  box27686_29_gram822_run0_eq

def box27686_29_gram822 : Tree 12 := .close 22 0x5296957492a3a2735273a9539753956296525471537192a032a0a94075a390a3a2735273a073a37153717031
private theorem box27686_29_gram822_checked : box27686_29_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram821_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram822_run (by decide +kernel)

private def box27686_29_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram821_right.bind (run row27686Orientation.signs 32 0x9560954060a996b898b6a67590a39873a9539562965260527632a0314031862192a032a0a940954086b998b697a387a375a392a390a39873a2738273527381732173a0735073a37143717031))).map Grid.toRows)
private def box27686_29_gram823_run0 : Option (Grid 12) := box27686_29_gram823_run0Rows.map Grid.ofRows
private theorem box27686_29_gram823_run0_eq : (box27686_29_gram821_right.bind (run row27686Orientation.signs 32 0x9560954060a996b898b6a67590a39873a9539562965260527632a0314031862192a032a0a940954086b998b697a387a375a392a390a39873a2738273527381732173a0735073a37143717031)) = box27686_29_gram823_run0 := by decide +kernel

private def box27686_29_gram823_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram823_run0.bind (run row27686Orientation.signs 6 0x9560954060a996b898b6a675))).map Grid.toRows)
private def box27686_29_gram823_run32 : Option (Grid 12) := box27686_29_gram823_run32Rows.map Grid.ofRows
private theorem box27686_29_gram823_run32_eq : (box27686_29_gram823_run0.bind (run row27686Orientation.signs 6 0x9560954060a996b898b6a675)) = box27686_29_gram823_run32 := by decide +kernel

private theorem box27686_29_gram823_run : box27686_29_gram821_right.bind (run row27686Orientation.signs 38 0x9560954060a996b898b6a67590a39873a9539562965260527632a0314031862192a032a0a940954086b998b697a387a375a392a390a39873a2738273527381732173a0735073a37143717031) = box27686_29_gram823_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x9560954060a996b898b6a67590a39873a9539562965260527632a0314031862192a032a0a940954086b998b697a387a375a392a390a39873a2738273527381732173a0735073a37143717031 box27686_29_gram823_run0_eq (box27686_29_gram823_run32_eq)

def box27686_29_gram823 : Tree 12 := .close 38 0x9560954060a996b898b6a67590a39873a9539562965260527632a0314031862192a032a0a940954086b998b697a387a375a392a390a39873a2738273527381732173a0735073a37143717031
private theorem box27686_29_gram823_checked : box27686_29_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram821_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram823_run (by decide +kernel)

def box27686_29_gram821 : Tree 12 := .split 72 0x86b998b6984086b998b6849386b998b6956296528621984086b961a5a6539562965263529562965292a38493827352732173956292a032a0a9409840954092a390a38493a273527332a0a940984097a390a3a273817387a1847132a0a94096a390a38493a273817380735073a65363525471705196a032a0a9409840a67590a380a35273507387a175a1a4716371a031 3 7 (-7985284099849) box27686_29_gram822 box27686_29_gram823
private theorem box27686_29_gram821_checked : box27686_29_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram820_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram821_run box27686_29_gram821_left_eq box27686_29_gram821_right_eq box27686_29_gram822_checked box27686_29_gram823_checked

private def box27686_29_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram820_right.bind (run row27686Orientation.signs 30 0x975475a3549397539562965275a154715371437196a092a0a9409540a675957497a375a371a390a350a3a2735273a17375a154a173a1a471a371a031))).map Grid.toRows)
private def box27686_29_gram824_run0 : Option (Grid 12) := box27686_29_gram824_run0Rows.map Grid.ofRows
private theorem box27686_29_gram824_run0_eq : (box27686_29_gram820_right.bind (run row27686Orientation.signs 30 0x975475a3549397539562965275a154715371437196a092a0a9409540a675957497a375a371a390a350a3a2735273a17375a154a173a1a471a371a031)) = box27686_29_gram824_run0 := by decide +kernel

private theorem box27686_29_gram824_run : box27686_29_gram820_right.bind (run row27686Orientation.signs 30 0x975475a3549397539562965275a154715371437196a092a0a9409540a675957497a375a371a390a350a3a2735273a17375a154a173a1a471a371a031) = box27686_29_gram824_run0 :=
  box27686_29_gram824_run0_eq

def box27686_29_gram824 : Tree 12 := .close 30 0x975475a3549397539562965275a154715371437196a092a0a9409540a675957497a375a371a390a350a3a2735273a17375a154a173a1a471a371a031
private theorem box27686_29_gram824_checked : box27686_29_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram820_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram824_run (by decide +kernel)

def box27686_29_gram820 : Tree 12 := .split 28 0xa273605232a0a94090a38493a27332a0a9406320a2735273a471847154715371a03150314031327087a375a3a173a073a371537143717031 1 10 (149981016342984) box27686_29_gram821 box27686_29_gram824
private theorem box27686_29_gram820_checked : box27686_29_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram810_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram820_run box27686_29_gram820_left_eq box27686_29_gram820_right_eq box27686_29_gram821_checked box27686_29_gram824_checked

def box27686_29_gram810 : Tree 12 := .split 0 0x0 1 7 (-85577842500924) box27686_29_gram811 box27686_29_gram820
theorem box27686_29_gram810_checked : box27686_29_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram802_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram810_run box27686_29_gram810_left_eq box27686_29_gram810_right_eq box27686_29_gram811_checked box27686_29_gram820_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
