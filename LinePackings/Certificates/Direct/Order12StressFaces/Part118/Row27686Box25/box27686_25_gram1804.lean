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
private theorem box27686_25_gram1804_run : box27686_25_gram1782_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram1782_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram1782_right

private def box27686_25_gram1804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1782_right 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram1804_left : Option (Grid 12) := box27686_25_gram1804_leftRows.map Grid.ofRows
private theorem box27686_25_gram1804_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1782_right 0 0 1 7 (-61157902896872) false = box27686_25_gram1804_left := by decide +kernel

private def box27686_25_gram1804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1782_right 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram1804_right : Option (Grid 12) := box27686_25_gram1804_rightRows.map Grid.ofRows
private theorem box27686_25_gram1804_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1782_right 0 0 1 7 (-61157902896872) true = box27686_25_gram1804_right := by decide +kernel

private def box27686_25_gram1805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1804_left.bind (run row27686Orientation.signs 6 0x637240313270637143717031))).map Grid.toRows)
private def box27686_25_gram1805_run0 : Option (Grid 12) := box27686_25_gram1805_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1805_run0_eq : (box27686_25_gram1804_left.bind (run row27686Orientation.signs 6 0x637240313270637143717031)) = box27686_25_gram1805_run0 := by decide +kernel

private theorem box27686_25_gram1805_run : box27686_25_gram1804_left.bind (run row27686Orientation.signs 6 0x637240313270637143717031) = box27686_25_gram1805_run0 :=
  box27686_25_gram1805_run0_eq

private def box27686_25_gram1805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1805_run0 0 0 1 10 (128847213238437) false).map Grid.toRows)
private def box27686_25_gram1805_left : Option (Grid 12) := box27686_25_gram1805_leftRows.map Grid.ofRows
private theorem box27686_25_gram1805_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1805_run0 0 0 1 10 (128847213238437) false = box27686_25_gram1805_left := by decide +kernel

private def box27686_25_gram1805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1805_run0 0 0 1 10 (128847213238437) true).map Grid.toRows)
private def box27686_25_gram1805_right : Option (Grid 12) := box27686_25_gram1805_rightRows.map Grid.ofRows
private theorem box27686_25_gram1805_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1805_run0 0 0 1 10 (128847213238437) true = box27686_25_gram1805_right := by decide +kernel

private def box27686_25_gram1806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1805_left.bind (run row27686Orientation.signs 21 0x87a184719840527381738073327070515041503187a354715371a34184a7a67587a387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram1806_run0 : Option (Grid 12) := box27686_25_gram1806_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1806_run0_eq : (box27686_25_gram1805_left.bind (run row27686Orientation.signs 21 0x87a184719840527381738073327070515041503187a354715371a34184a7a67587a387a175a1a471a371)) = box27686_25_gram1806_run0 := by decide +kernel

private theorem box27686_25_gram1806_run : box27686_25_gram1805_left.bind (run row27686Orientation.signs 21 0x87a184719840527381738073327070515041503187a354715371a34184a7a67587a387a175a1a471a371) = box27686_25_gram1806_run0 :=
  box27686_25_gram1806_run0_eq

private def box27686_25_gram1806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1806_run0 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1806_left : Option (Grid 12) := box27686_25_gram1806_leftRows.map Grid.ofRows
private theorem box27686_25_gram1806_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1806_run0 0 0 3 7 (37394360342500) false = box27686_25_gram1806_left := by decide +kernel

private def box27686_25_gram1806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1806_run0 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1806_right : Option (Grid 12) := box27686_25_gram1806_rightRows.map Grid.ofRows
private theorem box27686_25_gram1806_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1806_run0 0 0 3 7 (37394360342500) true = box27686_25_gram1806_right := by decide +kernel

private def box27686_25_gram1807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1806_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a36352967186217621a9409840974086b996b861a596a390a3978382735273817321738073635287a1967197314031a62186213270a9409840914061a587a382a38493a983a2738273527381732173a0738073a6537653914390436352a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1807_run0 : Option (Grid 12) := box27686_25_gram1807_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1807_run0_eq : (box27686_25_gram1806_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b698a36352967186217621a9409840974086b996b861a596a390a3978382735273817321738073635287a1967197314031a62186213270a9409840914061a587a382a38493a983a2738273527381732173a0738073a6537653914390436352a3715371437170313270)) = box27686_25_gram1807_run0 := by decide +kernel

private def box27686_25_gram1807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1807_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b698a36352967186217621a9409840974086b996b861a596a390a39783827352738173217380736352))).map Grid.toRows)
private def box27686_25_gram1807_run32 : Option (Grid 12) := box27686_25_gram1807_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1807_run32_eq : (box27686_25_gram1807_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b698a36352967186217621a9409840974086b996b861a596a390a39783827352738173217380736352)) = box27686_25_gram1807_run32 := by decide +kernel

private theorem box27686_25_gram1807_run : box27686_25_gram1806_left.bind (run row27686Orientation.signs 56 0x63b996b8b39898b698a36352967186217621a9409840974086b996b861a596a390a3978382735273817321738073635287a1967197314031a62186213270a9409840914061a587a382a38493a983a2738273527381732173a0738073a6537653914390436352a3715371437170313270) = box27686_25_gram1807_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b698a36352967186217621a9409840974086b996b861a596a390a3978382735273817321738073635287a1967197314031a62186213270a9409840914061a587a382a38493a983a2738273527381732173a0738073a6537653914390436352a3715371437170313270 box27686_25_gram1807_run0_eq (box27686_25_gram1807_run32_eq)

def box27686_25_gram1807 : Tree 12 := .close 56 0x63b996b8b39898b698a36352967186217621a9409840974086b996b861a596a390a3978382735273817321738073635287a1967197314031a62186213270a9409840914061a587a382a38493a983a2738273527381732173a0738073a6537653914390436352a3715371437170313270
private theorem box27686_25_gram1807_checked : box27686_25_gram1807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1806_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1807_run (by decide +kernel)

private def box27686_25_gram1808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1806_right.bind (run row27686Orientation.signs 32 0x98b698a3967186217621a9409740914086b996b861a598a396a3978382738173217363529671705197314031a62186213270a940984061a587a382a38493a983a2738273527381732173a07380735073a6537653914390436352a37163715371437170313270))).map Grid.toRows)
private def box27686_25_gram1808_run0 : Option (Grid 12) := box27686_25_gram1808_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1808_run0_eq : (box27686_25_gram1806_right.bind (run row27686Orientation.signs 32 0x98b698a3967186217621a9409740914086b996b861a598a396a3978382738173217363529671705197314031a62186213270a940984061a587a382a38493a983a2738273527381732173a07380735073a6537653914390436352a37163715371437170313270)) = box27686_25_gram1808_run0 := by decide +kernel

private def box27686_25_gram1808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1808_run0.bind (run row27686Orientation.signs 19 0x98b698a3967186217621a9409740914086b996b861a598a396a3978382738173217363529671))).map Grid.toRows)
private def box27686_25_gram1808_run32 : Option (Grid 12) := box27686_25_gram1808_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1808_run32_eq : (box27686_25_gram1808_run0.bind (run row27686Orientation.signs 19 0x98b698a3967186217621a9409740914086b996b861a598a396a3978382738173217363529671)) = box27686_25_gram1808_run32 := by decide +kernel

private theorem box27686_25_gram1808_run : box27686_25_gram1806_right.bind (run row27686Orientation.signs 51 0x98b698a3967186217621a9409740914086b996b861a598a396a3978382738173217363529671705197314031a62186213270a940984061a587a382a38493a983a2738273527381732173a07380735073a6537653914390436352a37163715371437170313270) = box27686_25_gram1808_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b698a3967186217621a9409740914086b996b861a598a396a3978382738173217363529671705197314031a62186213270a940984061a587a382a38493a983a2738273527381732173a07380735073a6537653914390436352a37163715371437170313270 box27686_25_gram1808_run0_eq (box27686_25_gram1808_run32_eq)

def box27686_25_gram1808 : Tree 12 := .close 51 0x98b698a3967186217621a9409740914086b996b861a598a396a3978382738173217363529671705197314031a62186213270a940984061a587a382a38493a983a2738273527381732173a07380735073a6537653914390436352a37163715371437170313270
private theorem box27686_25_gram1808_checked : box27686_25_gram1808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1806_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1808_run (by decide +kernel)

def box27686_25_gram1806 : Tree 12 := .split 21 0x87a184719840527381738073327070515041503187a354715371a34184a7a67587a387a175a1a471a371 3 7 (37394360342500) box27686_25_gram1807 box27686_25_gram1808
private theorem box27686_25_gram1806_checked : box27686_25_gram1806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1805_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1806_run box27686_25_gram1806_left_eq box27686_25_gram1806_right_eq box27686_25_gram1807_checked box27686_25_gram1808_checked

private def box27686_25_gram1809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1805_right.bind (run row27686Orientation.signs 9 0x52733270705150315073537187a175a1a471))).map Grid.toRows)
private def box27686_25_gram1809_run0 : Option (Grid 12) := box27686_25_gram1809_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1809_run0_eq : (box27686_25_gram1805_right.bind (run row27686Orientation.signs 9 0x52733270705150315073537187a175a1a471)) = box27686_25_gram1809_run0 := by decide +kernel

private theorem box27686_25_gram1809_run : box27686_25_gram1805_right.bind (run row27686Orientation.signs 9 0x52733270705150315073537187a175a1a471) = box27686_25_gram1809_run0 :=
  box27686_25_gram1809_run0_eq

private def box27686_25_gram1809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1809_run0 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1809_left : Option (Grid 12) := box27686_25_gram1809_leftRows.map Grid.ofRows
private theorem box27686_25_gram1809_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1809_run0 0 0 3 7 (37394360342500) false = box27686_25_gram1809_left := by decide +kernel

private def box27686_25_gram1809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1809_run0 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1809_right : Option (Grid 12) := box27686_25_gram1809_rightRows.map Grid.ofRows
private theorem box27686_25_gram1809_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1809_run0 0 0 3 7 (37394360342500) true = box27686_25_gram1809_right := by decide +kernel

private def box27686_25_gram1810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1809_left.bind (run row27686Orientation.signs 32 0x817381628732826186b996b898b661a596719731a6218621762198409740914096b861a590a38493a983817387a182a184719731a6218621a940984061a590a38493a273827381732173807382a18471a05150314031a6213270a940984084a761a587a380a3a2732173a0738073a6537653914390436352a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram1810_run0 : Option (Grid 12) := box27686_25_gram1810_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1810_run0_eq : (box27686_25_gram1809_left.bind (run row27686Orientation.signs 32 0x817381628732826186b996b898b661a596719731a6218621762198409740914096b861a590a38493a983817387a182a184719731a6218621a940984061a590a38493a273827381732173807382a18471a05150314031a6213270a940984084a761a587a380a3a2732173a0738073a6537653914390436352a3715371437170313270)) = box27686_25_gram1810_run0 := by decide +kernel

private def box27686_25_gram1810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1810_run0.bind (run row27686Orientation.signs 32 0x817381628732826186b996b898b661a596719731a6218621762198409740914096b861a590a38493a983817387a182a184719731a6218621a940984061a590a38493))).map Grid.toRows)
private def box27686_25_gram1810_run32 : Option (Grid 12) := box27686_25_gram1810_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1810_run32_eq : (box27686_25_gram1810_run0.bind (run row27686Orientation.signs 32 0x817381628732826186b996b898b661a596719731a6218621762198409740914096b861a590a38493a983817387a182a184719731a6218621a940984061a590a38493)) = box27686_25_gram1810_run32 := by decide +kernel

private def box27686_25_gram1810_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1810_run32.bind (run row27686Orientation.signs 1 0x8173))).map Grid.toRows)
private def box27686_25_gram1810_run64 : Option (Grid 12) := box27686_25_gram1810_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1810_run64_eq : (box27686_25_gram1810_run32.bind (run row27686Orientation.signs 1 0x8173)) = box27686_25_gram1810_run64 := by decide +kernel

private theorem box27686_25_gram1810_run : box27686_25_gram1809_left.bind (run row27686Orientation.signs 65 0x817381628732826186b996b898b661a596719731a6218621762198409740914096b861a590a38493a983817387a182a184719731a6218621a940984061a590a38493a273827381732173807382a18471a05150314031a6213270a940984084a761a587a380a3a2732173a0738073a6537653914390436352a3715371437170313270) = box27686_25_gram1810_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x817381628732826186b996b898b661a596719731a6218621762198409740914096b861a590a38493a983817387a182a184719731a6218621a940984061a590a38493a273827381732173807382a18471a05150314031a6213270a940984084a761a587a380a3a2732173a0738073a6537653914390436352a3715371437170313270 box27686_25_gram1810_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x817381628732826186b996b898b661a596719731a6218621762198409740914096b861a590a38493a983817387a182a184719731a6218621a940984061a590a38493 box27686_25_gram1810_run32_eq (box27686_25_gram1810_run64_eq))

def box27686_25_gram1810 : Tree 12 := .close 65 0x817381628732826186b996b898b661a596719731a6218621762198409740914096b861a590a38493a983817387a182a184719731a6218621a940984061a590a38493a273827381732173807382a18471a05150314031a6213270a940984084a761a587a380a3a2732173a0738073a6537653914390436352a3715371437170313270
private theorem box27686_25_gram1810_checked : box27686_25_gram1810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1809_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1810_run (by decide +kernel)

private def box27686_25_gram1811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1809_right.bind (run row27686Orientation.signs 32 0x96b898b6967197318621762198409740914086b996b861a582a1967184719731a62186217621984061a590a38493a983a2738273817321738073914376a284714031a6213270a9409840914084a743a761a587a380a3a2732173a0738073a6536352a371537170313270))).map Grid.toRows)
private def box27686_25_gram1811_run0 : Option (Grid 12) := box27686_25_gram1811_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1811_run0_eq : (box27686_25_gram1809_right.bind (run row27686Orientation.signs 32 0x96b898b6967197318621762198409740914086b996b861a582a1967184719731a62186217621984061a590a38493a983a2738273817321738073914376a284714031a6213270a9409840914084a743a761a587a380a3a2732173a0738073a6536352a371537170313270)) = box27686_25_gram1811_run0 := by decide +kernel

private def box27686_25_gram1811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1811_run0.bind (run row27686Orientation.signs 21 0x96b898b6967197318621762198409740914086b996b861a582a1967184719731a62186217621984061a5))).map Grid.toRows)
private def box27686_25_gram1811_run32 : Option (Grid 12) := box27686_25_gram1811_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1811_run32_eq : (box27686_25_gram1811_run0.bind (run row27686Orientation.signs 21 0x96b898b6967197318621762198409740914086b996b861a582a1967184719731a62186217621984061a5)) = box27686_25_gram1811_run32 := by decide +kernel

private theorem box27686_25_gram1811_run : box27686_25_gram1809_right.bind (run row27686Orientation.signs 53 0x96b898b6967197318621762198409740914086b996b861a582a1967184719731a62186217621984061a590a38493a983a2738273817321738073914376a284714031a6213270a9409840914084a743a761a587a380a3a2732173a0738073a6536352a371537170313270) = box27686_25_gram1811_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x96b898b6967197318621762198409740914086b996b861a582a1967184719731a62186217621984061a590a38493a983a2738273817321738073914376a284714031a6213270a9409840914084a743a761a587a380a3a2732173a0738073a6536352a371537170313270 box27686_25_gram1811_run0_eq (box27686_25_gram1811_run32_eq)

def box27686_25_gram1811 : Tree 12 := .close 53 0x96b898b6967197318621762198409740914086b996b861a582a1967184719731a62186217621984061a590a38493a983a2738273817321738073914376a284714031a6213270a9409840914084a743a761a587a380a3a2732173a0738073a6536352a371537170313270
private theorem box27686_25_gram1811_checked : box27686_25_gram1811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1809_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1811_run (by decide +kernel)

def box27686_25_gram1809 : Tree 12 := .split 9 0x52733270705150315073537187a175a1a471 3 7 (37394360342500) box27686_25_gram1810 box27686_25_gram1811
private theorem box27686_25_gram1809_checked : box27686_25_gram1809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1805_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1809_run box27686_25_gram1809_left_eq box27686_25_gram1809_right_eq box27686_25_gram1810_checked box27686_25_gram1811_checked

def box27686_25_gram1805 : Tree 12 := .split 6 0x637240313270637143717031 1 10 (128847213238437) box27686_25_gram1806 box27686_25_gram1809
private theorem box27686_25_gram1805_checked : box27686_25_gram1805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1804_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1805_run box27686_25_gram1805_left_eq box27686_25_gram1805_right_eq box27686_25_gram1806_checked box27686_25_gram1809_checked

private def box27686_25_gram1812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1804_right.bind (run row27686Orientation.signs 7 0x637253714031327075a143717031))).map Grid.toRows)
private def box27686_25_gram1812_run0 : Option (Grid 12) := box27686_25_gram1812_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1812_run0_eq : (box27686_25_gram1804_right.bind (run row27686Orientation.signs 7 0x637253714031327075a143717031)) = box27686_25_gram1812_run0 := by decide +kernel

private theorem box27686_25_gram1812_run : box27686_25_gram1804_right.bind (run row27686Orientation.signs 7 0x637253714031327075a143717031) = box27686_25_gram1812_run0 :=
  box27686_25_gram1812_run0_eq

private def box27686_25_gram1812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1812_run0 0 0 1 10 (128847213238437) false).map Grid.toRows)
private def box27686_25_gram1812_left : Option (Grid 12) := box27686_25_gram1812_leftRows.map Grid.ofRows
private theorem box27686_25_gram1812_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1812_run0 0 0 1 10 (128847213238437) false = box27686_25_gram1812_left := by decide +kernel

private def box27686_25_gram1812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1812_run0 0 0 1 10 (128847213238437) true).map Grid.toRows)
private def box27686_25_gram1812_right : Option (Grid 12) := box27686_25_gram1812_rightRows.map Grid.ofRows
private theorem box27686_25_gram1812_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1812_run0 0 0 1 10 (128847213238437) true = box27686_25_gram1812_right := by decide +kernel

private def box27686_25_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1812_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a52173a621321061a5a2732173a6219840321061a52173a6213210a2732173847132102173321084a7217387a1321081732173807387a1321061a581732173a65363525371321087a35273217387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram1813_run0 : Option (Grid 12) := box27686_25_gram1813_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1813_run0_eq : (box27686_25_gram1812_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a52173a621321061a5a2732173a6219840321061a52173a6213210a2732173847132102173321084a7217387a1321081732173807387a1321061a581732173a65363525371321087a35273217387a175a1a471a371)) = box27686_25_gram1813_run0 := by decide +kernel

private def box27686_25_gram1813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1813_run0.bind (run row27686Orientation.signs 17 0x61a5a62161a5a62161a5a62161a52173a621321061a5a2732173a6219840321061a5))).map Grid.toRows)
private def box27686_25_gram1813_run32 : Option (Grid 12) := box27686_25_gram1813_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1813_run32_eq : (box27686_25_gram1813_run0.bind (run row27686Orientation.signs 17 0x61a5a62161a5a62161a5a62161a52173a621321061a5a2732173a6219840321061a5)) = box27686_25_gram1813_run32 := by decide +kernel

private theorem box27686_25_gram1813_run : box27686_25_gram1812_left.bind (run row27686Orientation.signs 49 0x61a5a62161a5a62161a5a62161a52173a621321061a5a2732173a6219840321061a52173a6213210a2732173847132102173321084a7217387a1321081732173807387a1321061a581732173a65363525371321087a35273217387a175a1a471a371) = box27686_25_gram1813_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x61a5a62161a5a62161a5a62161a52173a621321061a5a2732173a6219840321061a52173a6213210a2732173847132102173321084a7217387a1321081732173807387a1321061a581732173a65363525371321087a35273217387a175a1a471a371 box27686_25_gram1813_run0_eq (box27686_25_gram1813_run32_eq)

private def box27686_25_gram1813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1813_run32 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1813_left : Option (Grid 12) := box27686_25_gram1813_leftRows.map Grid.ofRows
private theorem box27686_25_gram1813_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1813_run32 0 0 3 7 (37394360342500) false = box27686_25_gram1813_left := by decide +kernel

private def box27686_25_gram1813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1813_run32 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1813_right : Option (Grid 12) := box27686_25_gram1813_rightRows.map Grid.ofRows
private theorem box27686_25_gram1813_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1813_run32 0 0 3 7 (37394360342500) true = box27686_25_gram1813_right := by decide +kernel

private def box27686_25_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1813_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671862176219840321086b996b861a582735273817321738073967184719731a6218621762198409140321087a382a38493a2738273817321737653914390436352a37153714371))).map Grid.toRows)
private def box27686_25_gram1814_run0 : Option (Grid 12) := box27686_25_gram1814_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1814_run0_eq : (box27686_25_gram1813_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663529671862176219840321086b996b861a582735273817321738073967184719731a6218621762198409140321087a382a38493a2738273817321737653914390436352a37153714371)) = box27686_25_gram1814_run0 := by decide +kernel

private def box27686_25_gram1814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1814_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b663529671862176219840))).map Grid.toRows)
private def box27686_25_gram1814_run32 : Option (Grid 12) := box27686_25_gram1814_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1814_run32_eq : (box27686_25_gram1814_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b663529671862176219840)) = box27686_25_gram1814_run32 := by decide +kernel

private theorem box27686_25_gram1814_run : box27686_25_gram1813_left.bind (run row27686Orientation.signs 41 0x63b996b8b39898b663529671862176219840321086b996b861a582735273817321738073967184719731a6218621762198409140321087a382a38493a2738273817321737653914390436352a37153714371) = box27686_25_gram1814_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b663529671862176219840321086b996b861a582735273817321738073967184719731a6218621762198409140321087a382a38493a2738273817321737653914390436352a37153714371 box27686_25_gram1814_run0_eq (box27686_25_gram1814_run32_eq)

def box27686_25_gram1814 : Tree 12 := .close 41 0x63b996b8b39898b663529671862176219840321086b996b861a582735273817321738073967184719731a6218621762198409140321087a382a38493a2738273817321737653914390436352a37153714371
private theorem box27686_25_gram1814_checked : box27686_25_gram1814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1813_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1814_run (by decide +kernel)

private def box27686_25_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1813_right.bind (run row27686Orientation.signs 32 0x409898b6967184719731862176219840914086b996b861a582738173217380739143904387a19671847197314031a6218621762198409140321043a761a587a382a38493a2738273817321738073765391439043a37143717031a621))).map Grid.toRows)
private def box27686_25_gram1815_run0 : Option (Grid 12) := box27686_25_gram1815_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1815_run0_eq : (box27686_25_gram1813_right.bind (run row27686Orientation.signs 32 0x409898b6967184719731862176219840914086b996b861a582738173217380739143904387a19671847197314031a6218621762198409140321043a761a587a382a38493a2738273817321738073765391439043a37143717031a621)) = box27686_25_gram1815_run0 := by decide +kernel

private def box27686_25_gram1815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1815_run0.bind (run row27686Orientation.signs 14 0x409898b6967184719731862176219840914086b996b861a582738173))).map Grid.toRows)
private def box27686_25_gram1815_run32 : Option (Grid 12) := box27686_25_gram1815_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1815_run32_eq : (box27686_25_gram1815_run0.bind (run row27686Orientation.signs 14 0x409898b6967184719731862176219840914086b996b861a582738173)) = box27686_25_gram1815_run32 := by decide +kernel

private theorem box27686_25_gram1815_run : box27686_25_gram1813_right.bind (run row27686Orientation.signs 46 0x409898b6967184719731862176219840914086b996b861a582738173217380739143904387a19671847197314031a6218621762198409140321043a761a587a382a38493a2738273817321738073765391439043a37143717031a621) = box27686_25_gram1815_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409898b6967184719731862176219840914086b996b861a582738173217380739143904387a19671847197314031a6218621762198409140321043a761a587a382a38493a2738273817321738073765391439043a37143717031a621 box27686_25_gram1815_run0_eq (box27686_25_gram1815_run32_eq)

def box27686_25_gram1815 : Tree 12 := .close 46 0x409898b6967184719731862176219840914086b996b861a582738173217380739143904387a19671847197314031a6218621762198409140321043a761a587a382a38493a2738273817321738073765391439043a37143717031a621
private theorem box27686_25_gram1815_checked : box27686_25_gram1815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1813_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1815_run (by decide +kernel)

def box27686_25_gram1813 : Tree 12 := .split 49 0x61a5a62161a5a62161a5a62161a52173a621321061a5a2732173a6219840321061a52173a6213210a2732173847132102173321084a7217387a1321081732173807387a1321061a581732173a65363525371321087a35273217387a175a1a471a371 3 7 (37394360342500) box27686_25_gram1814 box27686_25_gram1815
private theorem box27686_25_gram1813_checked : box27686_25_gram1813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1812_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1813_run box27686_25_gram1813_left_eq box27686_25_gram1813_right_eq box27686_25_gram1814_checked box27686_25_gram1815_checked

private def box27686_25_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1812_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a52173a621321061a5a2732173a621321061a521737653a621321061a5a2732173503132102173a6536352537132105273217387a175a1a471a371))).map Grid.toRows)
private def box27686_25_gram1816_run0 : Option (Grid 12) := box27686_25_gram1816_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1816_run0_eq : (box27686_25_gram1812_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a52173a621321061a5a2732173a621321061a521737653a621321061a5a2732173503132102173a6536352537132105273217387a175a1a471a371)) = box27686_25_gram1816_run0 := by decide +kernel

private def box27686_25_gram1816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1816_run0.bind (run row27686Orientation.signs 4 0x61a5a62161a5a621))).map Grid.toRows)
private def box27686_25_gram1816_run32 : Option (Grid 12) := box27686_25_gram1816_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1816_run32_eq : (box27686_25_gram1816_run0.bind (run row27686Orientation.signs 4 0x61a5a62161a5a621)) = box27686_25_gram1816_run32 := by decide +kernel

private theorem box27686_25_gram1816_run : box27686_25_gram1812_right.bind (run row27686Orientation.signs 36 0x61a5a62161a5a62161a5a62161a52173a621321061a5a2732173a621321061a521737653a621321061a5a2732173503132102173a6536352537132105273217387a175a1a471a371) = box27686_25_gram1816_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a5a62161a5a62161a5a62161a52173a621321061a5a2732173a621321061a521737653a621321061a5a2732173503132102173a6536352537132105273217387a175a1a471a371 box27686_25_gram1816_run0_eq (box27686_25_gram1816_run32_eq)

private def box27686_25_gram1816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1816_run32 0 0 3 7 (37394360342500) false).map Grid.toRows)
private def box27686_25_gram1816_left : Option (Grid 12) := box27686_25_gram1816_leftRows.map Grid.ofRows
private theorem box27686_25_gram1816_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1816_run32 0 0 3 7 (37394360342500) false = box27686_25_gram1816_left := by decide +kernel

private def box27686_25_gram1816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1816_run32 0 0 3 7 (37394360342500) true).map Grid.toRows)
private def box27686_25_gram1816_right : Option (Grid 12) := box27686_25_gram1816_rightRows.map Grid.ofRows
private theorem box27686_25_gram1816_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1816_run32 0 0 3 7 (37394360342500) true = box27686_25_gram1816_right := by decide +kernel

private def box27686_25_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1816_left.bind (run row27686Orientation.signs 32 0x86b998b682732173967186217621321086b998b661a58273217382a19671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a2738273217382a196719731a62186217621a94098409140321061a590a3a27382732173a940321084a721738073a6213210a2738173217387a182a1321061a58173217391439043a05150314031a621321043a787a3a2732173a0735073a371537143717031))).map Grid.toRows)
private def box27686_25_gram1817_run0 : Option (Grid 12) := box27686_25_gram1817_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1817_run0_eq : (box27686_25_gram1816_left.bind (run row27686Orientation.signs 32 0x86b998b682732173967186217621321086b998b661a58273217382a19671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a2738273217382a196719731a62186217621a94098409140321061a590a3a27382732173a940321084a721738073a6213210a2738173217387a182a1321061a58173217391439043a05150314031a621321043a787a3a2732173a0735073a371537143717031)) = box27686_25_gram1817_run0 := by decide +kernel

private def box27686_25_gram1817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1817_run0.bind (run row27686Orientation.signs 32 0x86b998b682732173967186217621321086b998b661a58273217382a19671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a2738273217382a196719731a62186217621a94098409140321061a590a3a27382732173a940))).map Grid.toRows)
private def box27686_25_gram1817_run32 : Option (Grid 12) := box27686_25_gram1817_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1817_run32_eq : (box27686_25_gram1817_run0.bind (run row27686Orientation.signs 32 0x86b998b682732173967186217621321086b998b661a58273217382a19671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a2738273217382a196719731a62186217621a94098409140321061a590a3a27382732173a940)) = box27686_25_gram1817_run32 := by decide +kernel

private def box27686_25_gram1817_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1817_run32.bind (run row27686Orientation.signs 31 0x86b998b682732173967186217621321086b998b661a58273217382a19671a62186217621321086b998b661a5a273827321739671a62186217621321086b9))).map Grid.toRows)
private def box27686_25_gram1817_run64 : Option (Grid 12) := box27686_25_gram1817_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1817_run64_eq : (box27686_25_gram1817_run32.bind (run row27686Orientation.signs 31 0x86b998b682732173967186217621321086b998b661a58273217382a19671a62186217621321086b998b661a5a273827321739671a62186217621321086b9)) = box27686_25_gram1817_run64 := by decide +kernel

private theorem box27686_25_gram1817_run : box27686_25_gram1816_left.bind (run row27686Orientation.signs 95 0x86b998b682732173967186217621321086b998b661a58273217382a19671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a2738273217382a196719731a62186217621a94098409140321061a590a3a27382732173a940321084a721738073a6213210a2738173217387a182a1321061a58173217391439043a05150314031a621321043a787a3a2732173a0735073a371537143717031) = box27686_25_gram1817_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x86b998b682732173967186217621321086b998b661a58273217382a19671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a2738273217382a196719731a62186217621a94098409140321061a590a3a27382732173a940321084a721738073a6213210a2738173217387a182a1321061a58173217391439043a05150314031a621321043a787a3a2732173a0735073a371537143717031 box27686_25_gram1817_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x86b998b682732173967186217621321086b998b661a58273217382a19671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a2738273217382a196719731a62186217621a94098409140321061a590a3a27382732173a940 box27686_25_gram1817_run32_eq (box27686_25_gram1817_run64_eq))

private def box27686_25_gram1817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1817_run64 0 0 1 7 (-55487416472573) false).map Grid.toRows)
private def box27686_25_gram1817_left : Option (Grid 12) := box27686_25_gram1817_leftRows.map Grid.ofRows
private theorem box27686_25_gram1817_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1817_run64 0 0 1 7 (-55487416472573) false = box27686_25_gram1817_left := by decide +kernel

private def box27686_25_gram1817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1817_run64 0 0 1 7 (-55487416472573) true).map Grid.toRows)
private def box27686_25_gram1817_right : Option (Grid 12) := box27686_25_gram1817_rightRows.map Grid.ofRows
private theorem box27686_25_gram1817_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1817_run64 0 0 1 7 (-55487416472573) true = box27686_25_gram1817_right := by decide +kernel

private def box27686_25_gram1818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1817_left.bind (run row27686Orientation.signs 22 0x98b686a59873857396719731a6217621984086b984a798b687a32173914375a19671a3715371437197419731))).map Grid.toRows)
private def box27686_25_gram1818_run0 : Option (Grid 12) := box27686_25_gram1818_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1818_run0_eq : (box27686_25_gram1817_left.bind (run row27686Orientation.signs 22 0x98b686a59873857396719731a6217621984086b984a798b687a32173914375a19671a3715371437197419731)) = box27686_25_gram1818_run0 := by decide +kernel

private theorem box27686_25_gram1818_run : box27686_25_gram1817_left.bind (run row27686Orientation.signs 22 0x98b686a59873857396719731a6217621984086b984a798b687a32173914375a19671a3715371437197419731) = box27686_25_gram1818_run0 :=
  box27686_25_gram1818_run0_eq

def box27686_25_gram1818 : Tree 12 := .close 22 0x98b686a59873857396719731a6217621984086b984a798b687a32173914375a19671a3715371437197419731
private theorem box27686_25_gram1818_checked : box27686_25_gram1818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1817_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1818_run (by decide +kernel)

private def box27686_25_gram1819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1817_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1939873817387a196718671973176219840914086b984a798b6617587a390a381732173a073914387a175a19671a371437197317031862176213210))).map Grid.toRows)
private def box27686_25_gram1819_run0 : Option (Grid 12) := box27686_25_gram1819_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1819_run0_eq : (box27686_25_gram1817_right.bind (run row27686Orientation.signs 32 0x61b8b19898b6b1939873817387a196718671973176219840914086b984a798b6617587a390a381732173a073914387a175a19671a371437197317031862176213210)) = box27686_25_gram1819_run0 := by decide +kernel

private def box27686_25_gram1819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1819_run0.bind (run row27686Orientation.signs 1 0x61b8))).map Grid.toRows)
private def box27686_25_gram1819_run32 : Option (Grid 12) := box27686_25_gram1819_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1819_run32_eq : (box27686_25_gram1819_run0.bind (run row27686Orientation.signs 1 0x61b8)) = box27686_25_gram1819_run32 := by decide +kernel

private theorem box27686_25_gram1819_run : box27686_25_gram1817_right.bind (run row27686Orientation.signs 33 0x61b8b19898b6b1939873817387a196718671973176219840914086b984a798b6617587a390a381732173a073914387a175a19671a371437197317031862176213210) = box27686_25_gram1819_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61b8b19898b6b1939873817387a196718671973176219840914086b984a798b6617587a390a381732173a073914387a175a19671a371437197317031862176213210 box27686_25_gram1819_run0_eq (box27686_25_gram1819_run32_eq)

def box27686_25_gram1819 : Tree 12 := .close 33 0x61b8b19898b6b1939873817387a196718671973176219840914086b984a798b6617587a390a381732173a073914387a175a19671a371437197317031862176213210
private theorem box27686_25_gram1819_checked : box27686_25_gram1819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1817_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1819_run (by decide +kernel)

def box27686_25_gram1817 : Tree 12 := .split 95 0x86b998b682732173967186217621321086b998b661a58273217382a19671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a273827321739671a62186217621321086b998b661a5a2738273217382a196719731a62186217621a94098409140321061a590a3a27382732173a940321084a721738073a6213210a2738173217387a182a1321061a58173217391439043a05150314031a621321043a787a3a2732173a0735073a371537143717031 1 7 (-55487416472573) box27686_25_gram1818 box27686_25_gram1819
private theorem box27686_25_gram1817_checked : box27686_25_gram1817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1816_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1817_run box27686_25_gram1817_left_eq box27686_25_gram1817_right_eq box27686_25_gram1818_checked box27686_25_gram1819_checked

private def box27686_25_gram1820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1816_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a56072605296716471a62186217621984086b996b884a798b661a5a27382735273217387a182a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a1967170519731a6218621762198409140321061a5a273827381732173807350739143904382a170514031a621321084a743a761a587a3a27321735073a37153717031a621))).map Grid.toRows)
private def box27686_25_gram1820_run0 : Option (Grid 12) := box27686_25_gram1820_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1820_run0_eq : (box27686_25_gram1816_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a56072605296716471a62186217621984086b996b884a798b661a5a27382735273217387a182a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a1967170519731a6218621762198409140321061a5a273827381732173807350739143904382a170514031a621321084a743a761a587a3a27321735073a37153717031a621)) = box27686_25_gram1820_run0 := by decide +kernel

private def box27686_25_gram1820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1820_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a56072605296716471a62186217621984086b996b884a798b661a5a27382735273217387a182a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a196717051))).map Grid.toRows)
private def box27686_25_gram1820_run32 : Option (Grid 12) := box27686_25_gram1820_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1820_run32_eq : (box27686_25_gram1820_run0.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b661a56072605296716471a62186217621984086b996b884a798b661a5a27382735273217387a182a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a196717051)) = box27686_25_gram1820_run32 := by decide +kernel

private def box27686_25_gram1820_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1820_run32.bind (run row27686Orientation.signs 13 0x6431649063b996b8b39898b661a56072605296716471a6218621))).map Grid.toRows)
private def box27686_25_gram1820_run64 : Option (Grid 12) := box27686_25_gram1820_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1820_run64_eq : (box27686_25_gram1820_run32.bind (run row27686Orientation.signs 13 0x6431649063b996b8b39898b661a56072605296716471a6218621)) = box27686_25_gram1820_run64 := by decide +kernel

private theorem box27686_25_gram1820_run : box27686_25_gram1816_right.bind (run row27686Orientation.signs 77 0x6431649063b996b8b39898b661a56072605296716471a62186217621984086b996b884a798b661a5a27382735273217387a182a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a1967170519731a6218621762198409140321061a5a273827381732173807350739143904382a170514031a621321084a743a761a587a3a27321735073a37153717031a621) = box27686_25_gram1820_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x6431649063b996b8b39898b661a56072605296716471a62186217621984086b996b884a798b661a5a27382735273217387a182a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a1967170519731a6218621762198409140321061a5a273827381732173807350739143904382a170514031a621321084a743a761a587a3a27321735073a37153717031a621 box27686_25_gram1820_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x6431649063b996b8b39898b661a56072605296716471a62186217621984086b996b884a798b661a5a27382735273217387a182a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a196717051 box27686_25_gram1820_run32_eq (box27686_25_gram1820_run64_eq))

def box27686_25_gram1820 : Tree 12 := .close 77 0x6431649063b996b8b39898b661a56072605296716471a62186217621984086b996b884a798b661a5a27382735273217387a182a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a1967170519731a6218621762198409140321061a5a273827381732173807350739143904382a170514031a621321084a743a761a587a3a27321735073a37153717031a621
private theorem box27686_25_gram1820_checked : box27686_25_gram1820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1816_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1820_run (by decide +kernel)

def box27686_25_gram1816 : Tree 12 := .split 36 0x61a5a62161a5a62161a5a62161a52173a621321061a5a2732173a621321061a521737653a621321061a5a2732173503132102173a6536352537132105273217387a175a1a471a371 3 7 (37394360342500) box27686_25_gram1817 box27686_25_gram1820
private theorem box27686_25_gram1816_checked : box27686_25_gram1816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1812_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1816_run box27686_25_gram1816_left_eq box27686_25_gram1816_right_eq box27686_25_gram1817_checked box27686_25_gram1820_checked

def box27686_25_gram1812 : Tree 12 := .split 7 0x637253714031327075a143717031 1 10 (128847213238437) box27686_25_gram1813 box27686_25_gram1816
private theorem box27686_25_gram1812_checked : box27686_25_gram1812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1804_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1812_run box27686_25_gram1812_left_eq box27686_25_gram1812_right_eq box27686_25_gram1813_checked box27686_25_gram1816_checked

def box27686_25_gram1804 : Tree 12 := .split 0 0x0 1 7 (-61157902896872) box27686_25_gram1805 box27686_25_gram1812
theorem box27686_25_gram1804_checked : box27686_25_gram1804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1782_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1804_run box27686_25_gram1804_left_eq box27686_25_gram1804_right_eq box27686_25_gram1805_checked box27686_25_gram1812_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
