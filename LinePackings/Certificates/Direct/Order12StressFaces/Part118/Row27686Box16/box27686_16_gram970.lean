module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram969_left.bind (run row27686Orientation.signs 2 0x75a1a941))).map Grid.toRows)
private def box27686_16_gram970_run0 : Option (Grid 12) := box27686_16_gram970_run0Rows.map Grid.ofRows
private theorem box27686_16_gram970_run0_eq : (box27686_16_gram969_left.bind (run row27686Orientation.signs 2 0x75a1a941)) = box27686_16_gram970_run0 := by decide +kernel

private theorem box27686_16_gram970_run : box27686_16_gram969_left.bind (run row27686Orientation.signs 2 0x75a1a941) = box27686_16_gram970_run0 :=
  box27686_16_gram970_run0_eq

private def box27686_16_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram970_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram970_left : Option (Grid 12) := box27686_16_gram970_leftRows.map Grid.ofRows
private theorem box27686_16_gram970_left_eq : splitChild? row27686Orientation.signs box27686_16_gram970_run0 0 0 3 7 (27866141072741) false = box27686_16_gram970_left := by decide +kernel

private def box27686_16_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram970_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram970_right : Option (Grid 12) := box27686_16_gram970_rightRows.map Grid.ofRows
private theorem box27686_16_gram970_right_eq : splitChild? row27686Orientation.signs box27686_16_gram970_run0 0 0 3 7 (27866141072741) true = box27686_16_gram970_right := by decide +kernel

private theorem box27686_16_gram971_run : box27686_16_gram970_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram970_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram970_left

private def box27686_16_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram970_left 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram971_left : Option (Grid 12) := box27686_16_gram971_leftRows.map Grid.ofRows
private theorem box27686_16_gram971_left_eq : splitChild? row27686Orientation.signs box27686_16_gram970_left 0 0 1 7 (-79948863757265) false = box27686_16_gram971_left := by decide +kernel

private def box27686_16_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram970_left 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram971_right : Option (Grid 12) := box27686_16_gram971_rightRows.map Grid.ofRows
private theorem box27686_16_gram971_right_eq : splitChild? row27686Orientation.signs box27686_16_gram970_left 0 0 1 7 (-79948863757265) true = box27686_16_gram971_right := by decide +kernel

private def box27686_16_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram971_left.bind (run row27686Orientation.signs 18 0x8741b398849398739871a940974087a3a073a3419731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_16_gram972_run0 : Option (Grid 12) := box27686_16_gram972_run0Rows.map Grid.ofRows
private theorem box27686_16_gram972_run0_eq : (box27686_16_gram971_left.bind (run row27686Orientation.signs 18 0x8741b398849398739871a940974087a3a073a3419731403132709143a471a37143717031)) = box27686_16_gram972_run0 := by decide +kernel

private theorem box27686_16_gram972_run : box27686_16_gram971_left.bind (run row27686Orientation.signs 18 0x8741b398849398739871a940974087a3a073a3419731403132709143a471a37143717031) = box27686_16_gram972_run0 :=
  box27686_16_gram972_run0_eq

private def box27686_16_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram972_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram972_left : Option (Grid 12) := box27686_16_gram972_leftRows.map Grid.ofRows
private theorem box27686_16_gram972_left_eq : splitChild? row27686Orientation.signs box27686_16_gram972_run0 0 0 1 10 (126123127244601) false = box27686_16_gram972_left := by decide +kernel

private def box27686_16_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram972_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram972_right : Option (Grid 12) := box27686_16_gram972_rightRows.map Grid.ofRows
private theorem box27686_16_gram972_right_eq : splitChild? row27686Orientation.signs box27686_16_gram972_run0 0 0 1 10 (126123127244601) true = box27686_16_gram972_right := by decide +kernel

private def box27686_16_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram972_left.bind (run row27686Orientation.signs 9 0x40a880a4a094a983a0738073a471a371a341))).map Grid.toRows)
private def box27686_16_gram973_run0 : Option (Grid 12) := box27686_16_gram973_run0Rows.map Grid.ofRows
private theorem box27686_16_gram973_run0_eq : (box27686_16_gram972_left.bind (run row27686Orientation.signs 9 0x40a880a4a094a983a0738073a471a371a341)) = box27686_16_gram973_run0 := by decide +kernel

private theorem box27686_16_gram973_run : box27686_16_gram972_left.bind (run row27686Orientation.signs 9 0x40a880a4a094a983a0738073a471a371a341) = box27686_16_gram973_run0 :=
  box27686_16_gram973_run0_eq

def box27686_16_gram973 : Tree 12 := .close 9 0x40a880a4a094a983a0738073a471a371a341
private theorem box27686_16_gram973_checked : box27686_16_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram972_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram973_run (by decide +kernel)

private def box27686_16_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram972_right.bind (run row27686Orientation.signs 26 0x52b6b2a3b573a273b781b398b198b794917498a3b193a9839783527391738173a341a940917497a387a3a983a07375a1a471a341))).map Grid.toRows)
private def box27686_16_gram974_run0 : Option (Grid 12) := box27686_16_gram974_run0Rows.map Grid.ofRows
private theorem box27686_16_gram974_run0_eq : (box27686_16_gram972_right.bind (run row27686Orientation.signs 26 0x52b6b2a3b573a273b781b398b198b794917498a3b193a9839783527391738173a341a940917497a387a3a983a07375a1a471a341)) = box27686_16_gram974_run0 := by decide +kernel

private theorem box27686_16_gram974_run : box27686_16_gram972_right.bind (run row27686Orientation.signs 26 0x52b6b2a3b573a273b781b398b198b794917498a3b193a9839783527391738173a341a940917497a387a3a983a07375a1a471a341) = box27686_16_gram974_run0 :=
  box27686_16_gram974_run0_eq

def box27686_16_gram974 : Tree 12 := .close 26 0x52b6b2a3b573a273b781b398b198b794917498a3b193a9839783527391738173a341a940917497a387a3a983a07375a1a471a341
private theorem box27686_16_gram974_checked : box27686_16_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram972_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram974_run (by decide +kernel)

def box27686_16_gram972 : Tree 12 := .split 18 0x8741b398849398739871a940974087a3a073a3419731403132709143a471a37143717031 1 10 (126123127244601) box27686_16_gram973 box27686_16_gram974
private theorem box27686_16_gram972_checked : box27686_16_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram971_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram972_run box27686_16_gram972_left_eq box27686_16_gram972_right_eq box27686_16_gram973_checked box27686_16_gram974_checked

private def box27686_16_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram971_right.bind (run row27686Orientation.signs 17 0x84939810807387a321736372a3415031403132709143a471a3716371537143717031))).map Grid.toRows)
private def box27686_16_gram975_run0 : Option (Grid 12) := box27686_16_gram975_run0Rows.map Grid.ofRows
private theorem box27686_16_gram975_run0_eq : (box27686_16_gram971_right.bind (run row27686Orientation.signs 17 0x84939810807387a321736372a3415031403132709143a471a3716371537143717031)) = box27686_16_gram975_run0 := by decide +kernel

private theorem box27686_16_gram975_run : box27686_16_gram971_right.bind (run row27686Orientation.signs 17 0x84939810807387a321736372a3415031403132709143a471a3716371537143717031) = box27686_16_gram975_run0 :=
  box27686_16_gram975_run0_eq

private def box27686_16_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram975_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram975_left : Option (Grid 12) := box27686_16_gram975_leftRows.map Grid.ofRows
private theorem box27686_16_gram975_left_eq : splitChild? row27686Orientation.signs box27686_16_gram975_run0 0 0 1 10 (126123127244601) false = box27686_16_gram975_left := by decide +kernel

private def box27686_16_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram975_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram975_right : Option (Grid 12) := box27686_16_gram975_rightRows.map Grid.ofRows
private theorem box27686_16_gram975_right_eq : splitChild? row27686Orientation.signs box27686_16_gram975_run0 0 0 1 10 (126123127244601) true = box27686_16_gram975_right := by decide +kernel

private def box27686_16_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram975_left.bind (run row27686Orientation.signs 32 0x6190618086b960a996b861a5a68598a396a390a38573a073807363526052a0918091967185717051874197315031a62186213270a940914063b996b8b39886a561a5917498a387a390a38493a98397838573a273827352738173a073a65376539843635285718471537170518741a341a940984084a7a67587a35273a073507387a175a1a471a371a341))).map Grid.toRows)
private def box27686_16_gram976_run0 : Option (Grid 12) := box27686_16_gram976_run0Rows.map Grid.ofRows
private theorem box27686_16_gram976_run0_eq : (box27686_16_gram975_left.bind (run row27686Orientation.signs 32 0x6190618086b960a996b861a5a68598a396a390a38573a073807363526052a0918091967185717051874197315031a62186213270a940914063b996b8b39886a561a5917498a387a390a38493a98397838573a273827352738173a073a65376539843635285718471537170518741a341a940984084a7a67587a35273a073507387a175a1a471a371a341)) = box27686_16_gram976_run0 := by decide +kernel

private def box27686_16_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram976_run0.bind (run row27686Orientation.signs 32 0x6190618086b960a996b861a5a68598a396a390a38573a073807363526052a0918091967185717051874197315031a62186213270a940914063b996b8b39886a561a5917498a387a390a3))).map Grid.toRows)
private def box27686_16_gram976_run32 : Option (Grid 12) := box27686_16_gram976_run32Rows.map Grid.ofRows
private theorem box27686_16_gram976_run32_eq : (box27686_16_gram976_run0.bind (run row27686Orientation.signs 32 0x6190618086b960a996b861a5a68598a396a390a38573a073807363526052a0918091967185717051874197315031a62186213270a940914063b996b8b39886a561a5917498a387a390a3)) = box27686_16_gram976_run32 := by decide +kernel

private def box27686_16_gram976_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram976_run32.bind (run row27686Orientation.signs 5 0x6190618086b960a996b8))).map Grid.toRows)
private def box27686_16_gram976_run64 : Option (Grid 12) := box27686_16_gram976_run64Rows.map Grid.ofRows
private theorem box27686_16_gram976_run64_eq : (box27686_16_gram976_run32.bind (run row27686Orientation.signs 5 0x6190618086b960a996b8)) = box27686_16_gram976_run64 := by decide +kernel

private theorem box27686_16_gram976_run : box27686_16_gram975_left.bind (run row27686Orientation.signs 69 0x6190618086b960a996b861a5a68598a396a390a38573a073807363526052a0918091967185717051874197315031a62186213270a940914063b996b8b39886a561a5917498a387a390a38493a98397838573a273827352738173a073a65376539843635285718471537170518741a341a940984084a7a67587a35273a073507387a175a1a471a371a341) = box27686_16_gram976_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x6190618086b960a996b861a5a68598a396a390a38573a073807363526052a0918091967185717051874197315031a62186213270a940914063b996b8b39886a561a5917498a387a390a38493a98397838573a273827352738173a073a65376539843635285718471537170518741a341a940984084a7a67587a35273a073507387a175a1a471a371a341 box27686_16_gram976_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x6190618086b960a996b861a5a68598a396a390a38573a073807363526052a0918091967185717051874197315031a62186213270a940914063b996b8b39886a561a5917498a387a390a3 box27686_16_gram976_run32_eq (box27686_16_gram976_run64_eq))

def box27686_16_gram976 : Tree 12 := .close 69 0x6190618086b960a996b861a5a68598a396a390a38573a073807363526052a0918091967185717051874197315031a62186213270a940914063b996b8b39886a561a5917498a387a390a38493a98397838573a273827352738173a073a65376539843635285718471537170518741a341a940984084a7a67587a35273a073507387a175a1a471a371a341
private theorem box27686_16_gram976_checked : box27686_16_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram975_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram976_run (by decide +kernel)

private def box27686_16_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram975_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5a693956296718621a9409840954096b861a592a390a3827381738073769263528471a051974187415031a6218621a9409840914061a587a392a382a390a38493a9839783a27382735273817380735073a6536352847154715371a341a940984084a787a35273a07387a175a1a471a341))).map Grid.toRows)
private def box27686_16_gram977_run0 : Option (Grid 12) := box27686_16_gram977_run0Rows.map Grid.ofRows
private theorem box27686_16_gram977_run0_eq : (box27686_16_gram975_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5a693956296718621a9409840954096b861a592a390a3827381738073769263528471a051974187415031a6218621a9409840914061a587a392a382a390a38493a9839783a27382735273817380735073a6536352847154715371a341a940984084a787a35273a07387a175a1a471a341)) = box27686_16_gram977_run0 := by decide +kernel

private def box27686_16_gram977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram977_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b696a5a693956296718621a9409840954096b861a592a390a3827381738073769263528471a051974187415031a6218621a940))).map Grid.toRows)
private def box27686_16_gram977_run32 : Option (Grid 12) := box27686_16_gram977_run32Rows.map Grid.ofRows
private theorem box27686_16_gram977_run32_eq : (box27686_16_gram977_run0.bind (run row27686Orientation.signs 29 0x63b996b8b39898b696a5a693956296718621a9409840954096b861a592a390a3827381738073769263528471a051974187415031a6218621a940)) = box27686_16_gram977_run32 := by decide +kernel

private theorem box27686_16_gram977_run : box27686_16_gram975_right.bind (run row27686Orientation.signs 61 0x63b996b8b39898b696a5a693956296718621a9409840954096b861a592a390a3827381738073769263528471a051974187415031a6218621a9409840914061a587a392a382a390a38493a9839783a27382735273817380735073a6536352847154715371a341a940984084a787a35273a07387a175a1a471a341) = box27686_16_gram977_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63b996b8b39898b696a5a693956296718621a9409840954096b861a592a390a3827381738073769263528471a051974187415031a6218621a9409840914061a587a392a382a390a38493a9839783a27382735273817380735073a6536352847154715371a341a940984084a787a35273a07387a175a1a471a341 box27686_16_gram977_run0_eq (box27686_16_gram977_run32_eq)

def box27686_16_gram977 : Tree 12 := .close 61 0x63b996b8b39898b696a5a693956296718621a9409840954096b861a592a390a3827381738073769263528471a051974187415031a6218621a9409840914061a587a392a382a390a38493a9839783a27382735273817380735073a6536352847154715371a341a940984084a787a35273a07387a175a1a471a341
private theorem box27686_16_gram977_checked : box27686_16_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram975_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram977_run (by decide +kernel)

def box27686_16_gram975 : Tree 12 := .split 17 0x84939810807387a321736372a3415031403132709143a471a3716371537143717031 1 10 (126123127244601) box27686_16_gram976 box27686_16_gram977
private theorem box27686_16_gram975_checked : box27686_16_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram971_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram975_run box27686_16_gram975_left_eq box27686_16_gram975_right_eq box27686_16_gram976_checked box27686_16_gram977_checked

def box27686_16_gram971 : Tree 12 := .split 0 0x0 1 7 (-79948863757265) box27686_16_gram972 box27686_16_gram975
private theorem box27686_16_gram971_checked : box27686_16_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram970_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram971_run box27686_16_gram971_left_eq box27686_16_gram971_right_eq box27686_16_gram972_checked box27686_16_gram975_checked

private theorem box27686_16_gram978_run : box27686_16_gram970_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram970_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram970_right

private def box27686_16_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram970_right 0 0 1 7 (-79948863757265) false).map Grid.toRows)
private def box27686_16_gram978_left : Option (Grid 12) := box27686_16_gram978_leftRows.map Grid.ofRows
private theorem box27686_16_gram978_left_eq : splitChild? row27686Orientation.signs box27686_16_gram970_right 0 0 1 7 (-79948863757265) false = box27686_16_gram978_left := by decide +kernel

private def box27686_16_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram970_right 0 0 1 7 (-79948863757265) true).map Grid.toRows)
private def box27686_16_gram978_right : Option (Grid 12) := box27686_16_gram978_rightRows.map Grid.ofRows
private theorem box27686_16_gram978_right_eq : splitChild? row27686Orientation.signs box27686_16_gram970_right 0 0 1 7 (-79948863757265) true = box27686_16_gram978_right := by decide +kernel

private def box27686_16_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram978_left.bind (run row27686Orientation.signs 21 0xa940b193b39898739740981097a387a3a0738073a34140313270a94087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_16_gram979_run0 : Option (Grid 12) := box27686_16_gram979_run0Rows.map Grid.ofRows
private theorem box27686_16_gram979_run0_eq : (box27686_16_gram978_left.bind (run row27686Orientation.signs 21 0xa940b193b39898739740981097a387a3a0738073a34140313270a94087a3a0739143a471a37143717031)) = box27686_16_gram979_run0 := by decide +kernel

private theorem box27686_16_gram979_run : box27686_16_gram978_left.bind (run row27686Orientation.signs 21 0xa940b193b39898739740981097a387a3a0738073a34140313270a94087a3a0739143a471a37143717031) = box27686_16_gram979_run0 :=
  box27686_16_gram979_run0_eq

private def box27686_16_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram979_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram979_left : Option (Grid 12) := box27686_16_gram979_leftRows.map Grid.ofRows
private theorem box27686_16_gram979_left_eq : splitChild? row27686Orientation.signs box27686_16_gram979_run0 0 0 1 10 (126123127244601) false = box27686_16_gram979_left := by decide +kernel

private def box27686_16_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram979_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram979_right : Option (Grid 12) := box27686_16_gram979_rightRows.map Grid.ofRows
private theorem box27686_16_gram979_right_eq : splitChild? row27686Orientation.signs box27686_16_gram979_run0 0 0 1 10 (126123127244601) true = box27686_16_gram979_right := by decide +kernel

private def box27686_16_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram979_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371))).map Grid.toRows)
private def box27686_16_gram980_run0 : Option (Grid 12) := box27686_16_gram980_run0Rows.map Grid.ofRows
private theorem box27686_16_gram980_run0_eq : (box27686_16_gram979_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371)) = box27686_16_gram980_run0 := by decide +kernel

private theorem box27686_16_gram980_run : box27686_16_gram979_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371) = box27686_16_gram980_run0 :=
  box27686_16_gram980_run0_eq

def box27686_16_gram980 : Tree 12 := .close 4 0xa094a983a471a371
private theorem box27686_16_gram980_checked : box27686_16_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram979_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram980_run (by decide +kernel)

private def box27686_16_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram979_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a2735273b792ba815371a34192a0a490b398b198b794917498a397a392a3a983a273a07375a1a341))).map Grid.toRows)
private def box27686_16_gram981_run0 : Option (Grid 12) := box27686_16_gram981_run0Rows.map Grid.ofRows
private theorem box27686_16_gram981_run0_eq : (box27686_16_gram979_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a2735273b792ba815371a34192a0a490b398b198b794917498a397a392a3a983a273a07375a1a341)) = box27686_16_gram981_run0 := by decide +kernel

private theorem box27686_16_gram981_run : box27686_16_gram979_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573a2735273b792ba815371a34192a0a490b398b198b794917498a397a392a3a983a273a07375a1a341) = box27686_16_gram981_run0 :=
  box27686_16_gram981_run0_eq

def box27686_16_gram981 : Tree 12 := .close 23 0x52b6b2a3b573a2735273b792ba815371a34192a0a490b398b198b794917498a397a392a3a983a273a07375a1a341
private theorem box27686_16_gram981_checked : box27686_16_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram979_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram981_run (by decide +kernel)

def box27686_16_gram979 : Tree 12 := .split 21 0xa940b193b39898739740981097a387a3a0738073a34140313270a94087a3a0739143a471a37143717031 1 10 (126123127244601) box27686_16_gram980 box27686_16_gram981
private theorem box27686_16_gram979_checked : box27686_16_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram978_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram979_run box27686_16_gram979_left_eq box27686_16_gram979_right_eq box27686_16_gram980_checked box27686_16_gram981_checked

private def box27686_16_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram978_right.bind (run row27686Orientation.signs 26 0x847187418493984084a78793849380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031))).map Grid.toRows)
private def box27686_16_gram982_run0 : Option (Grid 12) := box27686_16_gram982_run0Rows.map Grid.ofRows
private theorem box27686_16_gram982_run0_eq : (box27686_16_gram978_right.bind (run row27686Orientation.signs 26 0x847187418493984084a78793849380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031)) = box27686_16_gram982_run0 := by decide +kernel

private theorem box27686_16_gram982_run : box27686_16_gram978_right.bind (run row27686Orientation.signs 26 0x847187418493984084a78793849380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031) = box27686_16_gram982_run0 :=
  box27686_16_gram982_run0_eq

private def box27686_16_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram982_run0 0 0 1 10 (126123127244601) false).map Grid.toRows)
private def box27686_16_gram982_left : Option (Grid 12) := box27686_16_gram982_leftRows.map Grid.ofRows
private theorem box27686_16_gram982_left_eq : splitChild? row27686Orientation.signs box27686_16_gram982_run0 0 0 1 10 (126123127244601) false = box27686_16_gram982_left := by decide +kernel

private def box27686_16_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram982_run0 0 0 1 10 (126123127244601) true).map Grid.toRows)
private def box27686_16_gram982_right : Option (Grid 12) := box27686_16_gram982_rightRows.map Grid.ofRows
private theorem box27686_16_gram982_right_eq : splitChild? row27686Orientation.signs box27686_16_gram982_run0 0 0 1 10 (126123127244601) true = box27686_16_gram982_right := by decide +kernel

private def box27686_16_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram982_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b265b573b273b753ba81b781b5718741b398b198b794b184917498a3b193b7839783b5738173a653635253718741a341a490a940b39884a798a387a390a3a983b783987352738173a07375a1a471a3718741a341))).map Grid.toRows)
private def box27686_16_gram983_run0 : Option (Grid 12) := box27686_16_gram983_run0Rows.map Grid.ofRows
private theorem box27686_16_gram983_run0_eq : (box27686_16_gram982_left.bind (run row27686Orientation.signs 32 0x21b6b1a561a5b265b573b273b753ba81b781b5718741b398b198b794b184917498a3b193b7839783b5738173a653635253718741a341a490a940b39884a798a387a390a3a983b783987352738173a07375a1a471a3718741a341)) = box27686_16_gram983_run0 := by decide +kernel

private def box27686_16_gram983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram983_run0.bind (run row27686Orientation.signs 13 0x21b6b1a561a5b265b573b273b753ba81b781b5718741b398b198))).map Grid.toRows)
private def box27686_16_gram983_run32 : Option (Grid 12) := box27686_16_gram983_run32Rows.map Grid.ofRows
private theorem box27686_16_gram983_run32_eq : (box27686_16_gram983_run0.bind (run row27686Orientation.signs 13 0x21b6b1a561a5b265b573b273b753ba81b781b5718741b398b198)) = box27686_16_gram983_run32 := by decide +kernel

private theorem box27686_16_gram983_run : box27686_16_gram982_left.bind (run row27686Orientation.signs 45 0x21b6b1a561a5b265b573b273b753ba81b781b5718741b398b198b794b184917498a3b193b7839783b5738173a653635253718741a341a490a940b39884a798a387a390a3a983b783987352738173a07375a1a471a3718741a341) = box27686_16_gram983_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x21b6b1a561a5b265b573b273b753ba81b781b5718741b398b198b794b184917498a3b193b7839783b5738173a653635253718741a341a490a940b39884a798a387a390a3a983b783987352738173a07375a1a471a3718741a341 box27686_16_gram983_run0_eq (box27686_16_gram983_run32_eq)

def box27686_16_gram983 : Tree 12 := .close 45 0x21b6b1a561a5b265b573b273b753ba81b781b5718741b398b198b794b184917498a3b193b7839783b5738173a653635253718741a341a490a940b39884a798a387a390a3a983b783987352738173a07375a1a471a3718741a341
private theorem box27686_16_gram983_checked : box27686_16_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram982_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram983_run (by decide +kernel)

private def box27686_16_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram982_right.bind (run row27686Orientation.signs 32 0xa965a6939562967196b863b8b39861a598a3978376926352a621862192a0a9409840974061a592a390a3a983a273827352738173a0738073a65363529571847153718741a34187a35273817375a1a4718741a341))).map Grid.toRows)
private def box27686_16_gram984_run0 : Option (Grid 12) := box27686_16_gram984_run0Rows.map Grid.ofRows
private theorem box27686_16_gram984_run0_eq : (box27686_16_gram982_right.bind (run row27686Orientation.signs 32 0xa965a6939562967196b863b8b39861a598a3978376926352a621862192a0a9409840974061a592a390a3a983a273827352738173a0738073a65363529571847153718741a34187a35273817375a1a4718741a341)) = box27686_16_gram984_run0 := by decide +kernel

private def box27686_16_gram984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram984_run0.bind (run row27686Orientation.signs 10 0xa965a6939562967196b863b8b39861a598a39783))).map Grid.toRows)
private def box27686_16_gram984_run32 : Option (Grid 12) := box27686_16_gram984_run32Rows.map Grid.ofRows
private theorem box27686_16_gram984_run32_eq : (box27686_16_gram984_run0.bind (run row27686Orientation.signs 10 0xa965a6939562967196b863b8b39861a598a39783)) = box27686_16_gram984_run32 := by decide +kernel

private theorem box27686_16_gram984_run : box27686_16_gram982_right.bind (run row27686Orientation.signs 42 0xa965a6939562967196b863b8b39861a598a3978376926352a621862192a0a9409840974061a592a390a3a983a273827352738173a0738073a65363529571847153718741a34187a35273817375a1a4718741a341) = box27686_16_gram984_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa965a6939562967196b863b8b39861a598a3978376926352a621862192a0a9409840974061a592a390a3a983a273827352738173a0738073a65363529571847153718741a34187a35273817375a1a4718741a341 box27686_16_gram984_run0_eq (box27686_16_gram984_run32_eq)

def box27686_16_gram984 : Tree 12 := .close 42 0xa965a6939562967196b863b8b39861a598a3978376926352a621862192a0a9409840974061a592a390a3a983a273827352738173a0738073a65363529571847153718741a34187a35273817375a1a4718741a341
private theorem box27686_16_gram984_checked : box27686_16_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram982_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram984_run (by decide +kernel)

def box27686_16_gram982 : Tree 12 := .split 26 0x847187418493984084a78793849380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031 1 10 (126123127244601) box27686_16_gram983 box27686_16_gram984
private theorem box27686_16_gram982_checked : box27686_16_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram978_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram982_run box27686_16_gram982_left_eq box27686_16_gram982_right_eq box27686_16_gram983_checked box27686_16_gram984_checked

def box27686_16_gram978 : Tree 12 := .split 0 0x0 1 7 (-79948863757265) box27686_16_gram979 box27686_16_gram982
private theorem box27686_16_gram978_checked : box27686_16_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram970_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram978_run box27686_16_gram978_left_eq box27686_16_gram978_right_eq box27686_16_gram979_checked box27686_16_gram982_checked

def box27686_16_gram970 : Tree 12 := .split 2 0x75a1a941 3 7 (27866141072741) box27686_16_gram971 box27686_16_gram978
theorem box27686_16_gram970_checked : box27686_16_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram969_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram970_run box27686_16_gram970_left_eq box27686_16_gram970_right_eq box27686_16_gram971_checked box27686_16_gram978_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
