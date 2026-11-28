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
private def box27686_30_gram2829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2813_right.bind (run row27686Orientation.signs 9 0x32a0a273637232a0a273a031a072a3717031))).map Grid.toRows)
private def box27686_30_gram2829_run0 : Option (Grid 12) := box27686_30_gram2829_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2829_run0_eq : (box27686_30_gram2813_right.bind (run row27686Orientation.signs 9 0x32a0a273637232a0a273a031a072a3717031)) = box27686_30_gram2829_run0 := by decide +kernel

private theorem box27686_30_gram2829_run : box27686_30_gram2813_right.bind (run row27686Orientation.signs 9 0x32a0a273637232a0a273a031a072a3717031) = box27686_30_gram2829_run0 :=
  box27686_30_gram2829_run0_eq

private def box27686_30_gram2829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2829_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram2829_left : Option (Grid 12) := box27686_30_gram2829_leftRows.map Grid.ofRows
private theorem box27686_30_gram2829_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2829_run0 0 0 1 10 (153377337276481) false = box27686_30_gram2829_left := by decide +kernel

private def box27686_30_gram2829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2829_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram2829_right : Option (Grid 12) := box27686_30_gram2829_rightRows.map Grid.ofRows
private theorem box27686_30_gram2829_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2829_run0 0 0 1 10 (153377337276481) true = box27686_30_gram2829_right := by decide +kernel

private def box27686_30_gram2830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2829_left.bind (run row27686Orientation.signs 5 0x5273537143a775a154a1))).map Grid.toRows)
private def box27686_30_gram2830_run0 : Option (Grid 12) := box27686_30_gram2830_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2830_run0_eq : (box27686_30_gram2829_left.bind (run row27686Orientation.signs 5 0x5273537143a775a154a1)) = box27686_30_gram2830_run0 := by decide +kernel

private theorem box27686_30_gram2830_run : box27686_30_gram2829_left.bind (run row27686Orientation.signs 5 0x5273537143a775a154a1) = box27686_30_gram2830_run0 :=
  box27686_30_gram2830_run0_eq

private def box27686_30_gram2830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2830_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2830_left : Option (Grid 12) := box27686_30_gram2830_leftRows.map Grid.ofRows
private theorem box27686_30_gram2830_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2830_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2830_left := by decide +kernel

private def box27686_30_gram2830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2830_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2830_right : Option (Grid 12) := box27686_30_gram2830_rightRows.map Grid.ofRows
private theorem box27686_30_gram2830_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2830_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2830_right := by decide +kernel

private def box27686_30_gram2831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2830_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_30_gram2831_run0 : Option (Grid 12) := box27686_30_gram2831_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2831_run0_eq : (box27686_30_gram2830_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_30_gram2831_run0 := by decide +kernel

private theorem box27686_30_gram2831_run : box27686_30_gram2830_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_30_gram2831_run0 :=
  box27686_30_gram2831_run0_eq

private def box27686_30_gram2831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2831_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2831_left : Option (Grid 12) := box27686_30_gram2831_leftRows.map Grid.ofRows
private theorem box27686_30_gram2831_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2831_run0 0 0 3 7 (62869152204140) false = box27686_30_gram2831_left := by decide +kernel

private def box27686_30_gram2831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2831_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2831_right : Option (Grid 12) := box27686_30_gram2831_rightRows.map Grid.ofRows
private theorem box27686_30_gram2831_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2831_run0 0 0 3 7 (62869152204140) true = box27686_30_gram2831_right := by decide +kernel

private def box27686_30_gram2832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2831_left.bind (run row27686Orientation.signs 21 0x32a021a761a5a2732173957170519731403132a0957487a3a273a07350739143a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram2832_run0 : Option (Grid 12) := box27686_30_gram2832_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2832_run0_eq : (box27686_30_gram2831_left.bind (run row27686Orientation.signs 21 0x32a021a761a5a2732173957170519731403132a0957487a3a273a07350739143a072a371537143717031)) = box27686_30_gram2832_run0 := by decide +kernel

private theorem box27686_30_gram2832_run : box27686_30_gram2831_left.bind (run row27686Orientation.signs 21 0x32a021a761a5a2732173957170519731403132a0957487a3a273a07350739143a072a371537143717031) = box27686_30_gram2832_run0 :=
  box27686_30_gram2832_run0_eq

private def box27686_30_gram2832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2832_run0 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2832_left : Option (Grid 12) := box27686_30_gram2832_leftRows.map Grid.ofRows
private theorem box27686_30_gram2832_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2832_run0 0 0 1 10 (147763657034532) false = box27686_30_gram2832_left := by decide +kernel

private def box27686_30_gram2832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2832_run0 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2832_right : Option (Grid 12) := box27686_30_gram2832_rightRows.map Grid.ofRows
private theorem box27686_30_gram2832_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2832_run0 0 0 1 10 (147763657034532) true = box27686_30_gram2832_right := by decide +kernel

private def box27686_30_gram2833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2832_left.bind (run row27686Orientation.signs 23 0x862161a582732173a62132a021a761a5a2732173a051503132a085738173a07353717051a62161a587a175a1a621))).map Grid.toRows)
private def box27686_30_gram2833_run0 : Option (Grid 12) := box27686_30_gram2833_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2833_run0_eq : (box27686_30_gram2832_left.bind (run row27686Orientation.signs 23 0x862161a582732173a62132a021a761a5a2732173a051503132a085738173a07353717051a62161a587a175a1a621)) = box27686_30_gram2833_run0 := by decide +kernel

private theorem box27686_30_gram2833_run : box27686_30_gram2832_left.bind (run row27686Orientation.signs 23 0x862161a582732173a62132a021a761a5a2732173a051503132a085738173a07353717051a62161a587a175a1a621) = box27686_30_gram2833_run0 :=
  box27686_30_gram2833_run0_eq

private def box27686_30_gram2833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2833_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2833_left : Option (Grid 12) := box27686_30_gram2833_leftRows.map Grid.ofRows
private theorem box27686_30_gram2833_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2833_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2833_left := by decide +kernel

private def box27686_30_gram2833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2833_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2833_right : Option (Grid 12) := box27686_30_gram2833_rightRows.map Grid.ofRows
private theorem box27686_30_gram2833_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2833_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2833_right := by decide +kernel

private def box27686_30_gram2834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2833_left.bind (run row27686Orientation.signs 32 0x976196317631762163b996b8b39898b663756175217398a282a1967197318621762192a032a0a94086b921a798b696756175a27381732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_30_gram2834_run0 : Option (Grid 12) := box27686_30_gram2834_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2834_run0_eq : (box27686_30_gram2833_left.bind (run row27686Orientation.signs 32 0x976196317631762163b996b8b39898b663756175217398a282a1967197318621762192a032a0a94086b921a798b696756175a27381732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621)) = box27686_30_gram2834_run0 := by decide +kernel

private def box27686_30_gram2834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2834_run0.bind (run row27686Orientation.signs 13 0x976196317631762163b996b8b39898b663756175217398a282a1))).map Grid.toRows)
private def box27686_30_gram2834_run32 : Option (Grid 12) := box27686_30_gram2834_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2834_run32_eq : (box27686_30_gram2834_run0.bind (run row27686Orientation.signs 13 0x976196317631762163b996b8b39898b663756175217398a282a1)) = box27686_30_gram2834_run32 := by decide +kernel

private theorem box27686_30_gram2834_run : box27686_30_gram2833_left.bind (run row27686Orientation.signs 45 0x976196317631762163b996b8b39898b663756175217398a282a1967197318621762192a032a0a94086b921a798b696756175a27381732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621) = box27686_30_gram2834_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x976196317631762163b996b8b39898b663756175217398a282a1967197318621762192a032a0a94086b921a798b696756175a27381732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621 box27686_30_gram2834_run0_eq (box27686_30_gram2834_run32_eq)

def box27686_30_gram2834 : Tree 12 := .close 45 0x976196317631762163b996b8b39898b663756175217398a282a1967197318621762192a032a0a94086b921a798b696756175a27381732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621
private theorem box27686_30_gram2834_checked : box27686_30_gram2834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2833_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2834_run (by decide +kernel)

private def box27686_30_gram2835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2833_right.bind (run row27686Orientation.signs 32 0x816286b186b981a798b6b176b79487a382a3b193827398a2b792a372b16282a19671973192a032a0a94032a721a76175b38487a384a3a27391439043a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_30_gram2835_run0 : Option (Grid 12) := box27686_30_gram2835_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2835_run0_eq : (box27686_30_gram2833_right.bind (run row27686Orientation.signs 32 0x816286b186b981a798b6b176b79487a382a3b193827398a2b792a372b16282a19671973192a032a0a94032a721a76175b38487a384a3a27391439043a07275a1a471a371437170317621)) = box27686_30_gram2835_run0 := by decide +kernel

private def box27686_30_gram2835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2835_run0.bind (run row27686Orientation.signs 5 0x816286b186b981a798b6))).map Grid.toRows)
private def box27686_30_gram2835_run32 : Option (Grid 12) := box27686_30_gram2835_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2835_run32_eq : (box27686_30_gram2835_run0.bind (run row27686Orientation.signs 5 0x816286b186b981a798b6)) = box27686_30_gram2835_run32 := by decide +kernel

private theorem box27686_30_gram2835_run : box27686_30_gram2833_right.bind (run row27686Orientation.signs 37 0x816286b186b981a798b6b176b79487a382a3b193827398a2b792a372b16282a19671973192a032a0a94032a721a76175b38487a384a3a27391439043a07275a1a471a371437170317621) = box27686_30_gram2835_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x816286b186b981a798b6b176b79487a382a3b193827398a2b792a372b16282a19671973192a032a0a94032a721a76175b38487a384a3a27391439043a07275a1a471a371437170317621 box27686_30_gram2835_run0_eq (box27686_30_gram2835_run32_eq)

def box27686_30_gram2835 : Tree 12 := .close 37 0x816286b186b981a798b6b176b79487a382a3b193827398a2b792a372b16282a19671973192a032a0a94032a721a76175b38487a384a3a27391439043a07275a1a471a371437170317621
private theorem box27686_30_gram2835_checked : box27686_30_gram2835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2833_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2835_run (by decide +kernel)

def box27686_30_gram2833 : Tree 12 := .split 23 0x862161a582732173a62132a021a761a5a2732173a051503132a085738173a07353717051a62161a587a175a1a621 1 7 (-46305293228487) box27686_30_gram2834 box27686_30_gram2835
private theorem box27686_30_gram2833_checked : box27686_30_gram2833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2832_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2833_run box27686_30_gram2833_left_eq box27686_30_gram2833_right_eq box27686_30_gram2834_checked box27686_30_gram2835_checked

private def box27686_30_gram2836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2832_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6b38496a36371a62186217621632132a0a9409840213086b984a721a798b661a587a396a390a380a3a273827398a281a2a37287a182a16371a0314031a62186217621632192a032a0a940213043a721a761a587a390a3a2738273a073a3727051a62132a0a940213032a721a761a587a3a2738173a073507387a175a180a1a471a371a621))).map Grid.toRows)
private def box27686_30_gram2836_run0 : Option (Grid 12) := box27686_30_gram2836_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2836_run0_eq : (box27686_30_gram2832_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6b38496a36371a62186217621632132a0a9409840213086b984a721a798b661a587a396a390a380a3a273827398a281a2a37287a182a16371a0314031a62186217621632192a032a0a940213043a721a761a587a390a3a2738273a073a3727051a62132a0a940213032a721a761a587a3a2738173a073507387a175a180a1a471a371a621)) = box27686_30_gram2836_run0 := by decide +kernel

private def box27686_30_gram2836_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2836_run0.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6b38496a36371a62186217621632132a0a9409840213086b984a721a798b661a587a396a390a380a3a273827398a281a2a37287a182a16371a0314031a621862176216321))).map Grid.toRows)
private def box27686_30_gram2836_run32 : Option (Grid 12) := box27686_30_gram2836_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2836_run32_eq : (box27686_30_gram2836_run0.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6b38496a36371a62186217621632132a0a9409840213086b984a721a798b661a587a396a390a380a3a273827398a281a2a37287a182a16371a0314031a621862176216321)) = box27686_30_gram2836_run32 := by decide +kernel

private def box27686_30_gram2836_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2836_run32.bind (run row27686Orientation.signs 6 0x63b996b898b6b3a6b38496a3))).map Grid.toRows)
private def box27686_30_gram2836_run64 : Option (Grid 12) := box27686_30_gram2836_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2836_run64_eq : (box27686_30_gram2836_run32.bind (run row27686Orientation.signs 6 0x63b996b898b6b3a6b38496a3)) = box27686_30_gram2836_run64 := by decide +kernel

private theorem box27686_30_gram2836_run : box27686_30_gram2832_right.bind (run row27686Orientation.signs 70 0x63b996b898b6b3a6b38496a36371a62186217621632132a0a9409840213086b984a721a798b661a587a396a390a380a3a273827398a281a2a37287a182a16371a0314031a62186217621632192a032a0a940213043a721a761a587a390a3a2738273a073a3727051a62132a0a940213032a721a761a587a3a2738173a073507387a175a180a1a471a371a621) = box27686_30_gram2836_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x63b996b898b6b3a6b38496a36371a62186217621632132a0a9409840213086b984a721a798b661a587a396a390a380a3a273827398a281a2a37287a182a16371a0314031a62186217621632192a032a0a940213043a721a761a587a390a3a2738273a073a3727051a62132a0a940213032a721a761a587a3a2738173a073507387a175a180a1a471a371a621 box27686_30_gram2836_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x63b996b898b6b3a6b38496a36371a62186217621632132a0a9409840213086b984a721a798b661a587a396a390a380a3a273827398a281a2a37287a182a16371a0314031a621862176216321 box27686_30_gram2836_run32_eq (box27686_30_gram2836_run64_eq))

def box27686_30_gram2836 : Tree 12 := .close 70 0x63b996b898b6b3a6b38496a36371a62186217621632132a0a9409840213086b984a721a798b661a587a396a390a380a3a273827398a281a2a37287a182a16371a0314031a62186217621632192a032a0a940213043a721a761a587a390a3a2738273a073a3727051a62132a0a940213032a721a761a587a3a2738173a073507387a175a180a1a471a371a621
private theorem box27686_30_gram2836_checked : box27686_30_gram2836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2832_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2836_run (by decide +kernel)

def box27686_30_gram2832 : Tree 12 := .split 21 0x32a021a761a5a2732173957170519731403132a0957487a3a273a07350739143a072a371537143717031 1 10 (147763657034532) box27686_30_gram2833 box27686_30_gram2836
private theorem box27686_30_gram2832_checked : box27686_30_gram2832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2831_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2832_run box27686_30_gram2832_left_eq box27686_30_gram2832_right_eq box27686_30_gram2833_checked box27686_30_gram2836_checked

private def box27686_30_gram2837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2831_right.bind (run row27686Orientation.signs 32 0x87a390a3a27382738173217380739143a37287a14031762132a0a94043a721a787a390a3a27381732173a073a37232a061a587a3a273a073a37287a1a62132a0a27381732173a073a37232a0a94061a587a390a3a273a073a372a62132a021a761a5a273a073a37232a0a940a2732173a073a37280a170515031403132a032a7a273a0735073a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram2837_run0 : Option (Grid 12) := box27686_30_gram2837_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2837_run0_eq : (box27686_30_gram2831_right.bind (run row27686Orientation.signs 32 0x87a390a3a27382738173217380739143a37287a14031762132a0a94043a721a787a390a3a27381732173a073a37232a061a587a3a273a073a37287a1a62132a0a27381732173a073a37232a0a94061a587a390a3a273a073a372a62132a021a761a5a273a073a37232a0a940a2732173a073a37280a170515031403132a032a7a273a0735073a072a371537143717031)) = box27686_30_gram2837_run0 := by decide +kernel

private def box27686_30_gram2837_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2837_run0.bind (run row27686Orientation.signs 32 0x87a390a3a27382738173217380739143a37287a14031762132a0a94043a721a787a390a3a27381732173a073a37232a061a587a3a273a073a37287a1a62132a0a27381732173a073a37232a0a94061a5))).map Grid.toRows)
private def box27686_30_gram2837_run32 : Option (Grid 12) := box27686_30_gram2837_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2837_run32_eq : (box27686_30_gram2837_run0.bind (run row27686Orientation.signs 32 0x87a390a3a27382738173217380739143a37287a14031762132a0a94043a721a787a390a3a27381732173a073a37232a061a587a3a273a073a37287a1a62132a0a27381732173a073a37232a0a94061a5)) = box27686_30_gram2837_run32 := by decide +kernel

private def box27686_30_gram2837_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2837_run32.bind (run row27686Orientation.signs 8 0x87a390a3a27382738173217380739143))).map Grid.toRows)
private def box27686_30_gram2837_run64 : Option (Grid 12) := box27686_30_gram2837_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2837_run64_eq : (box27686_30_gram2837_run32.bind (run row27686Orientation.signs 8 0x87a390a3a27382738173217380739143)) = box27686_30_gram2837_run64 := by decide +kernel

private theorem box27686_30_gram2837_run : box27686_30_gram2831_right.bind (run row27686Orientation.signs 72 0x87a390a3a27382738173217380739143a37287a14031762132a0a94043a721a787a390a3a27381732173a073a37232a061a587a3a273a073a37287a1a62132a0a27381732173a073a37232a0a94061a587a390a3a273a073a372a62132a021a761a5a273a073a37232a0a940a2732173a073a37280a170515031403132a032a7a273a0735073a072a371537143717031) = box27686_30_gram2837_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x87a390a3a27382738173217380739143a37287a14031762132a0a94043a721a787a390a3a27381732173a073a37232a061a587a3a273a073a37287a1a62132a0a27381732173a073a37232a0a94061a587a390a3a273a073a372a62132a021a761a5a273a073a37232a0a940a2732173a073a37280a170515031403132a032a7a273a0735073a072a371537143717031 box27686_30_gram2837_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x87a390a3a27382738173217380739143a37287a14031762132a0a94043a721a787a390a3a27381732173a073a37232a061a587a3a273a073a37287a1a62132a0a27381732173a073a37232a0a94061a5 box27686_30_gram2837_run32_eq (box27686_30_gram2837_run64_eq))

private def box27686_30_gram2837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2837_run64 0 0 1 10 (147763657034532) false).map Grid.toRows)
private def box27686_30_gram2837_left : Option (Grid 12) := box27686_30_gram2837_leftRows.map Grid.ofRows
private theorem box27686_30_gram2837_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2837_run64 0 0 1 10 (147763657034532) false = box27686_30_gram2837_left := by decide +kernel

private def box27686_30_gram2837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2837_run64 0 0 1 10 (147763657034532) true).map Grid.toRows)
private def box27686_30_gram2837_right : Option (Grid 12) := box27686_30_gram2837_rightRows.map Grid.ofRows
private theorem box27686_30_gram2837_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2837_run64 0 0 1 10 (147763657034532) true = box27686_30_gram2837_right := by decide +kernel

private def box27686_30_gram2838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2837_left.bind (run row27686Orientation.signs 32 0x73627631632132a063b996b8b39898b661a5a273a3729671a6218621762132a0984086b996b884a721a798b687a390a3a273827321738073a3729671a051705197315031862132a0a940984086b984a798b68173a073807397539543914387a196715371705140318621984084a743a761a5817350739753954387a175a154a182a1a47195419731a621))).map Grid.toRows)
private def box27686_30_gram2838_run0 : Option (Grid 12) := box27686_30_gram2838_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2838_run0_eq : (box27686_30_gram2837_left.bind (run row27686Orientation.signs 32 0x73627631632132a063b996b8b39898b661a5a273a3729671a6218621762132a0984086b996b884a721a798b687a390a3a273827321738073a3729671a051705197315031862132a0a940984086b984a798b68173a073807397539543914387a196715371705140318621984084a743a761a5817350739753954387a175a154a182a1a47195419731a621)) = box27686_30_gram2838_run0 := by decide +kernel

private def box27686_30_gram2838_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2838_run0.bind (run row27686Orientation.signs 32 0x73627631632132a063b996b8b39898b661a5a273a3729671a6218621762132a0984086b996b884a721a798b687a390a3a273827321738073a3729671a051705197315031862132a0a940))).map Grid.toRows)
private def box27686_30_gram2838_run32 : Option (Grid 12) := box27686_30_gram2838_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2838_run32_eq : (box27686_30_gram2838_run0.bind (run row27686Orientation.signs 32 0x73627631632132a063b996b8b39898b661a5a273a3729671a6218621762132a0984086b996b884a721a798b687a390a3a273827321738073a3729671a051705197315031862132a0a940)) = box27686_30_gram2838_run32 := by decide +kernel

private def box27686_30_gram2838_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2838_run32.bind (run row27686Orientation.signs 5 0x73627631632132a063b9))).map Grid.toRows)
private def box27686_30_gram2838_run64 : Option (Grid 12) := box27686_30_gram2838_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2838_run64_eq : (box27686_30_gram2838_run32.bind (run row27686Orientation.signs 5 0x73627631632132a063b9)) = box27686_30_gram2838_run64 := by decide +kernel

private theorem box27686_30_gram2838_run : box27686_30_gram2837_left.bind (run row27686Orientation.signs 69 0x73627631632132a063b996b8b39898b661a5a273a3729671a6218621762132a0984086b996b884a721a798b687a390a3a273827321738073a3729671a051705197315031862132a0a940984086b984a798b68173a073807397539543914387a196715371705140318621984084a743a761a5817350739753954387a175a154a182a1a47195419731a621) = box27686_30_gram2838_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x73627631632132a063b996b8b39898b661a5a273a3729671a6218621762132a0984086b996b884a721a798b687a390a3a273827321738073a3729671a051705197315031862132a0a940984086b984a798b68173a073807397539543914387a196715371705140318621984084a743a761a5817350739753954387a175a154a182a1a47195419731a621 box27686_30_gram2838_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x73627631632132a063b996b8b39898b661a5a273a3729671a6218621762132a0984086b996b884a721a798b687a390a3a273827321738073a3729671a051705197315031862132a0a940 box27686_30_gram2838_run32_eq (box27686_30_gram2838_run64_eq))

def box27686_30_gram2838 : Tree 12 := .close 69 0x73627631632132a063b996b8b39898b661a5a273a3729671a6218621762132a0984086b996b884a721a798b687a390a3a273827321738073a3729671a051705197315031862132a0a940984086b984a798b68173a073807397539543914387a196715371705140318621984084a743a761a5817350739753954387a175a154a182a1a47195419731a621
private theorem box27686_30_gram2838_checked : box27686_30_gram2838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2837_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2838_run (by decide +kernel)

private def box27686_30_gram2839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2837_right.bind (run row27686Orientation.signs 32 0x90b898b6b0a6ba868675b08487a396a385a390a380a3b0838573a073807370a2a372a0325371a6217621a3216321602132a0a94098402130321084a732a721a761a587a390a3a27387a185a175a180a1a371a031a621))).map Grid.toRows)
private def box27686_30_gram2839_run0 : Option (Grid 12) := box27686_30_gram2839_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2839_run0_eq : (box27686_30_gram2837_right.bind (run row27686Orientation.signs 32 0x90b898b6b0a6ba868675b08487a396a385a390a380a3b0838573a073807370a2a372a0325371a6217621a3216321602132a0a94098402130321084a732a721a761a587a390a3a27387a185a175a180a1a371a031a621)) = box27686_30_gram2839_run0 := by decide +kernel

private def box27686_30_gram2839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2839_run0.bind (run row27686Orientation.signs 11 0x90b898b6b0a6ba868675b08487a396a385a390a380a3))).map Grid.toRows)
private def box27686_30_gram2839_run32 : Option (Grid 12) := box27686_30_gram2839_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2839_run32_eq : (box27686_30_gram2839_run0.bind (run row27686Orientation.signs 11 0x90b898b6b0a6ba868675b08487a396a385a390a380a3)) = box27686_30_gram2839_run32 := by decide +kernel

private theorem box27686_30_gram2839_run : box27686_30_gram2837_right.bind (run row27686Orientation.signs 43 0x90b898b6b0a6ba868675b08487a396a385a390a380a3b0838573a073807370a2a372a0325371a6217621a3216321602132a0a94098402130321084a732a721a761a587a390a3a27387a185a175a180a1a371a031a621) = box27686_30_gram2839_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x90b898b6b0a6ba868675b08487a396a385a390a380a3b0838573a073807370a2a372a0325371a6217621a3216321602132a0a94098402130321084a732a721a761a587a390a3a27387a185a175a180a1a371a031a621 box27686_30_gram2839_run0_eq (box27686_30_gram2839_run32_eq)

def box27686_30_gram2839 : Tree 12 := .close 43 0x90b898b6b0a6ba868675b08487a396a385a390a380a3b0838573a073807370a2a372a0325371a6217621a3216321602132a0a94098402130321084a732a721a761a587a390a3a27387a185a175a180a1a371a031a621
private theorem box27686_30_gram2839_checked : box27686_30_gram2839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2837_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2839_run (by decide +kernel)

def box27686_30_gram2837 : Tree 12 := .split 72 0x87a390a3a27382738173217380739143a37287a14031762132a0a94043a721a787a390a3a27381732173a073a37232a061a587a3a273a073a37287a1a62132a0a27381732173a073a37232a0a94061a587a390a3a273a073a372a62132a021a761a5a273a073a37232a0a940a2732173a073a37280a170515031403132a032a7a273a0735073a072a371537143717031 1 10 (147763657034532) box27686_30_gram2838 box27686_30_gram2839
private theorem box27686_30_gram2837_checked : box27686_30_gram2837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2831_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2837_run box27686_30_gram2837_left_eq box27686_30_gram2837_right_eq box27686_30_gram2838_checked box27686_30_gram2839_checked

def box27686_30_gram2831 : Tree 12 := .split 2 0x75a1a471 3 7 (62869152204140) box27686_30_gram2832 box27686_30_gram2837
private theorem box27686_30_gram2831_checked : box27686_30_gram2831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2830_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2831_run box27686_30_gram2831_left_eq box27686_30_gram2831_right_eq box27686_30_gram2832_checked box27686_30_gram2837_checked

private def box27686_30_gram2840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2830_right.bind (run row27686Orientation.signs 32 0x6072b57176216021a9406175b38480a3b493b193b78195414031762184a7b384b18487a390a3b493b19381732173914370a2a37287a132a0a94084a743a721a7b38487a390a3a27381a2a37287a132a0a94084a743a721a76175a273827381732173a37287a14031762132a0b79487a3a273a0519731503132a080a153715341a03161a5a27321735073a65376539143a072635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_30_gram2840_run0 : Option (Grid 12) := box27686_30_gram2840_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2840_run0_eq : (box27686_30_gram2830_right.bind (run row27686Orientation.signs 32 0x6072b57176216021a9406175b38480a3b493b193b78195414031762184a7b384b18487a390a3b493b19381732173914370a2a37287a132a0a94084a743a721a7b38487a390a3a27381a2a37287a132a0a94084a743a721a76175a273827381732173a37287a14031762132a0b79487a3a273a0519731503132a080a153715341a03161a5a27321735073a65376539143a072635275a1a4715471a371537143717031)) = box27686_30_gram2840_run0 := by decide +kernel

private def box27686_30_gram2840_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2840_run0.bind (run row27686Orientation.signs 32 0x6072b57176216021a9406175b38480a3b493b193b78195414031762184a7b384b18487a390a3b493b19381732173914370a2a37287a132a0a94084a743a721a7b38487a390a3a27381a2a37287a132a0a94084a743a721a76175a273827381732173))).map Grid.toRows)
private def box27686_30_gram2840_run32 : Option (Grid 12) := box27686_30_gram2840_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2840_run32_eq : (box27686_30_gram2840_run0.bind (run row27686Orientation.signs 32 0x6072b57176216021a9406175b38480a3b493b193b78195414031762184a7b384b18487a390a3b493b19381732173914370a2a37287a132a0a94084a743a721a7b38487a390a3a27381a2a37287a132a0a94084a743a721a76175a273827381732173)) = box27686_30_gram2840_run32 := by decide +kernel

private def box27686_30_gram2840_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2840_run32.bind (run row27686Orientation.signs 17 0x6072b57176216021a9406175b38480a3b493b193b78195414031762184a7b384b184))).map Grid.toRows)
private def box27686_30_gram2840_run64 : Option (Grid 12) := box27686_30_gram2840_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2840_run64_eq : (box27686_30_gram2840_run32.bind (run row27686Orientation.signs 17 0x6072b57176216021a9406175b38480a3b493b193b78195414031762184a7b384b184)) = box27686_30_gram2840_run64 := by decide +kernel

private theorem box27686_30_gram2840_run : box27686_30_gram2830_right.bind (run row27686Orientation.signs 81 0x6072b57176216021a9406175b38480a3b493b193b78195414031762184a7b384b18487a390a3b493b19381732173914370a2a37287a132a0a94084a743a721a7b38487a390a3a27381a2a37287a132a0a94084a743a721a76175a273827381732173a37287a14031762132a0b79487a3a273a0519731503132a080a153715341a03161a5a27321735073a65376539143a072635275a1a4715471a371537143717031) = box27686_30_gram2840_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x6072b57176216021a9406175b38480a3b493b193b78195414031762184a7b384b18487a390a3b493b19381732173914370a2a37287a132a0a94084a743a721a7b38487a390a3a27381a2a37287a132a0a94084a743a721a76175a273827381732173a37287a14031762132a0b79487a3a273a0519731503132a080a153715341a03161a5a27321735073a65376539143a072635275a1a4715471a371537143717031 box27686_30_gram2840_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x6072b57176216021a9406175b38480a3b493b193b78195414031762184a7b384b18487a390a3b493b19381732173914370a2a37287a132a0a94084a743a721a7b38487a390a3a27381a2a37287a132a0a94084a743a721a76175a273827381732173 box27686_30_gram2840_run32_eq (box27686_30_gram2840_run64_eq))

private def box27686_30_gram2840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2840_run64 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2840_left : Option (Grid 12) := box27686_30_gram2840_leftRows.map Grid.ofRows
private theorem box27686_30_gram2840_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2840_run64 0 0 3 7 (62869152204140) false = box27686_30_gram2840_left := by decide +kernel

private def box27686_30_gram2840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2840_run64 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2840_right : Option (Grid 12) := box27686_30_gram2840_rightRows.map Grid.ofRows
private theorem box27686_30_gram2840_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2840_run64 0 0 3 7 (62869152204140) true = box27686_30_gram2840_right := by decide +kernel

private def box27686_30_gram2841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2840_left.bind (run row27686Orientation.signs 32 0x21b6b276b176b76575a3b593b193b283827395439143a372b34282a1b7814231762132a0b4902130321043a742a732a781a721a7b265b06587a352a390a3b593b493b083a2735273a072a37153717031))).map Grid.toRows)
private def box27686_30_gram2841_run0 : Option (Grid 12) := box27686_30_gram2841_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2841_run0_eq : (box27686_30_gram2840_left.bind (run row27686Orientation.signs 32 0x21b6b276b176b76575a3b593b193b283827395439143a372b34282a1b7814231762132a0b4902130321043a742a732a781a721a7b265b06587a352a390a3b593b493b083a2735273a072a37153717031)) = box27686_30_gram2841_run0 := by decide +kernel

private def box27686_30_gram2841_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2841_run0.bind (run row27686Orientation.signs 8 0x21b6b276b176b76575a3b593b193b283))).map Grid.toRows)
private def box27686_30_gram2841_run32 : Option (Grid 12) := box27686_30_gram2841_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2841_run32_eq : (box27686_30_gram2841_run0.bind (run row27686Orientation.signs 8 0x21b6b276b176b76575a3b593b193b283)) = box27686_30_gram2841_run32 := by decide +kernel

private theorem box27686_30_gram2841_run : box27686_30_gram2840_left.bind (run row27686Orientation.signs 40 0x21b6b276b176b76575a3b593b193b283827395439143a372b34282a1b7814231762132a0b4902130321043a742a732a781a721a7b265b06587a352a390a3b593b493b083a2735273a072a37153717031) = box27686_30_gram2841_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x21b6b276b176b76575a3b593b193b283827395439143a372b34282a1b7814231762132a0b4902130321043a742a732a781a721a7b265b06587a352a390a3b593b493b083a2735273a072a37153717031 box27686_30_gram2841_run0_eq (box27686_30_gram2841_run32_eq)

def box27686_30_gram2841 : Tree 12 := .close 40 0x21b6b276b176b76575a3b593b193b283827395439143a372b34282a1b7814231762132a0b4902130321043a742a732a781a721a7b265b06587a352a390a3b593b493b083a2735273a072a37153717031
private theorem box27686_30_gram2841_checked : box27686_30_gram2841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2840_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2841_run (by decide +kernel)

private def box27686_30_gram2842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2840_right.bind (run row27686Orientation.signs 2 0x312032a7))).map Grid.toRows)
private def box27686_30_gram2842_run0 : Option (Grid 12) := box27686_30_gram2842_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2842_run0_eq : (box27686_30_gram2840_right.bind (run row27686Orientation.signs 2 0x312032a7)) = box27686_30_gram2842_run0 := by decide +kernel

private theorem box27686_30_gram2842_run : box27686_30_gram2840_right.bind (run row27686Orientation.signs 2 0x312032a7) = box27686_30_gram2842_run0 :=
  box27686_30_gram2842_run0_eq

def box27686_30_gram2842 : Tree 12 := .close 2 0x312032a7
private theorem box27686_30_gram2842_checked : box27686_30_gram2842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2840_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2842_run (by decide +kernel)

def box27686_30_gram2840 : Tree 12 := .split 81 0x6072b57176216021a9406175b38480a3b493b193b78195414031762184a7b384b18487a390a3b493b19381732173914370a2a37287a132a0a94084a743a721a7b38487a390a3a27381a2a37287a132a0a94084a743a721a76175a273827381732173a37287a14031762132a0b79487a3a273a0519731503132a080a153715341a03161a5a27321735073a65376539143a072635275a1a4715471a371537143717031 3 7 (62869152204140) box27686_30_gram2841 box27686_30_gram2842
private theorem box27686_30_gram2840_checked : box27686_30_gram2840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2830_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2840_run box27686_30_gram2840_left_eq box27686_30_gram2840_right_eq box27686_30_gram2841_checked box27686_30_gram2842_checked

def box27686_30_gram2830 : Tree 12 := .split 5 0x5273537143a775a154a1 1 7 (-40828986136859) box27686_30_gram2831 box27686_30_gram2840
private theorem box27686_30_gram2830_checked : box27686_30_gram2830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2829_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2830_run box27686_30_gram2830_left_eq box27686_30_gram2830_right_eq box27686_30_gram2831_checked box27686_30_gram2840_checked

private def box27686_30_gram2843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2829_right.bind (run row27686Orientation.signs 27 0x321032a721a7a273a372a3212130321032a721a721a3a273a321321032a721a721a3a273a321321021a721a3a27332a0a273a371a031))).map Grid.toRows)
private def box27686_30_gram2843_run0 : Option (Grid 12) := box27686_30_gram2843_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2843_run0_eq : (box27686_30_gram2829_right.bind (run row27686Orientation.signs 27 0x321032a721a7a273a372a3212130321032a721a721a3a273a321321032a721a721a3a273a321321021a721a3a27332a0a273a371a031)) = box27686_30_gram2843_run0 := by decide +kernel

private theorem box27686_30_gram2843_run : box27686_30_gram2829_right.bind (run row27686Orientation.signs 27 0x321032a721a7a273a372a3212130321032a721a721a3a273a321321032a721a721a3a273a321321021a721a3a27332a0a273a371a031) = box27686_30_gram2843_run0 :=
  box27686_30_gram2843_run0_eq

def box27686_30_gram2843 : Tree 12 := .close 27 0x321032a721a7a273a372a3212130321032a721a721a3a273a321321032a721a721a3a273a321321021a721a3a27332a0a273a371a031
private theorem box27686_30_gram2843_checked : box27686_30_gram2843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2829_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2843_run (by decide +kernel)

def box27686_30_gram2829 : Tree 12 := .split 9 0x32a0a273637232a0a273a031a072a3717031 1 10 (153377337276481) box27686_30_gram2830 box27686_30_gram2843
theorem box27686_30_gram2829_checked : box27686_30_gram2829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2813_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2829_run box27686_30_gram2829_left_eq box27686_30_gram2829_right_eq box27686_30_gram2830_checked box27686_30_gram2843_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
