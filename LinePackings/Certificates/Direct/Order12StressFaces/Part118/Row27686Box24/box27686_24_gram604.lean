module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram560_right.bind (run row27686Orientation.signs 3 0x75a1a471a931))).map Grid.toRows)
private def box27686_24_gram604_run0 : Option (Grid 12) := box27686_24_gram604_run0Rows.map Grid.ofRows
private theorem box27686_24_gram604_run0_eq : (box27686_24_gram560_right.bind (run row27686Orientation.signs 3 0x75a1a471a931)) = box27686_24_gram604_run0 := by decide +kernel

private theorem box27686_24_gram604_run : box27686_24_gram560_right.bind (run row27686Orientation.signs 3 0x75a1a471a931) = box27686_24_gram604_run0 :=
  box27686_24_gram604_run0_eq

private def box27686_24_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram604_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram604_left : Option (Grid 12) := box27686_24_gram604_leftRows.map Grid.ofRows
private theorem box27686_24_gram604_left_eq : splitChild? row27686Orientation.signs box27686_24_gram604_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram604_left := by decide +kernel

private def box27686_24_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram604_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram604_right : Option (Grid 12) := box27686_24_gram604_rightRows.map Grid.ofRows
private theorem box27686_24_gram604_right_eq : splitChild? row27686Orientation.signs box27686_24_gram604_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram604_right := by decide +kernel

private def box27686_24_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram604_left.bind (run row27686Orientation.signs 25 0xa940213063203210217360522130321050312130527321739853954354715371a0314031327075a3a073a371537143717031))).map Grid.toRows)
private def box27686_24_gram605_run0 : Option (Grid 12) := box27686_24_gram605_run0Rows.map Grid.ofRows
private theorem box27686_24_gram605_run0_eq : (box27686_24_gram604_left.bind (run row27686Orientation.signs 25 0xa940213063203210217360522130321050312130527321739853954354715371a0314031327075a3a073a371537143717031)) = box27686_24_gram605_run0 := by decide +kernel

private theorem box27686_24_gram605_run : box27686_24_gram604_left.bind (run row27686Orientation.signs 25 0xa940213063203210217360522130321050312130527321739853954354715371a0314031327075a3a073a371537143717031) = box27686_24_gram605_run0 :=
  box27686_24_gram605_run0_eq

private def box27686_24_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram605_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram605_left : Option (Grid 12) := box27686_24_gram605_leftRows.map Grid.ofRows
private theorem box27686_24_gram605_left_eq : splitChild? row27686Orientation.signs box27686_24_gram605_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram605_left := by decide +kernel

private def box27686_24_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram605_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram605_right : Option (Grid 12) := box27686_24_gram605_rightRows.map Grid.ofRows
private theorem box27686_24_gram605_right_eq : splitChild? row27686Orientation.signs box27686_24_gram605_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram605_right := by decide +kernel

private def box27686_24_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram605_left.bind (run row27686Orientation.signs 26 0x605232a09840974080a3a2735273807384719741a031503140313270914087a375a390a38493a983a0739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram606_run0 : Option (Grid 12) := box27686_24_gram606_run0Rows.map Grid.ofRows
private theorem box27686_24_gram606_run0_eq : (box27686_24_gram605_left.bind (run row27686Orientation.signs 26 0x605232a09840974080a3a2735273807384719741a031503140313270914087a375a390a38493a983a0739143a371537143717031)) = box27686_24_gram606_run0 := by decide +kernel

private theorem box27686_24_gram606_run : box27686_24_gram605_left.bind (run row27686Orientation.signs 26 0x605232a09840974080a3a2735273807384719741a031503140313270914087a375a390a38493a983a0739143a371537143717031) = box27686_24_gram606_run0 :=
  box27686_24_gram606_run0_eq

private def box27686_24_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram606_run0 0 0 1 10 (151237100167742) false).map Grid.toRows)
private def box27686_24_gram606_left : Option (Grid 12) := box27686_24_gram606_leftRows.map Grid.ofRows
private theorem box27686_24_gram606_left_eq : splitChild? row27686Orientation.signs box27686_24_gram606_run0 0 0 1 10 (151237100167742) false = box27686_24_gram606_left := by decide +kernel

private def box27686_24_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram606_run0 0 0 1 10 (151237100167742) true).map Grid.toRows)
private def box27686_24_gram606_right : Option (Grid 12) := box27686_24_gram606_rightRows.map Grid.ofRows
private theorem box27686_24_gram606_right_eq : splitChild? row27686Orientation.signs box27686_24_gram606_run0 0 0 1 10 (151237100167742) true = box27686_24_gram606_right := by decide +kernel

private def box27686_24_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram606_left.bind (run row27686Orientation.signs 31 0x9610a67563526052763261a55273a653635232a090a3a2735273973132a0a94090a3a27332a0a940914090a3a273a041504132a0a94087a175a1a471a031))).map Grid.toRows)
private def box27686_24_gram607_run0 : Option (Grid 12) := box27686_24_gram607_run0Rows.map Grid.ofRows
private theorem box27686_24_gram607_run0_eq : (box27686_24_gram606_left.bind (run row27686Orientation.signs 31 0x9610a67563526052763261a55273a653635232a090a3a2735273973132a0a94090a3a27332a0a940914090a3a273a041504132a0a94087a175a1a471a031)) = box27686_24_gram607_run0 := by decide +kernel

private theorem box27686_24_gram607_run : box27686_24_gram606_left.bind (run row27686Orientation.signs 31 0x9610a67563526052763261a55273a653635232a090a3a2735273973132a0a94090a3a27332a0a940914090a3a273a041504132a0a94087a175a1a471a031) = box27686_24_gram607_run0 :=
  box27686_24_gram607_run0_eq

private def box27686_24_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram607_run0 0 0 3 7 (-22112221893231) false).map Grid.toRows)
private def box27686_24_gram607_left : Option (Grid 12) := box27686_24_gram607_leftRows.map Grid.ofRows
private theorem box27686_24_gram607_left_eq : splitChild? row27686Orientation.signs box27686_24_gram607_run0 0 0 3 7 (-22112221893231) false = box27686_24_gram607_left := by decide +kernel

private def box27686_24_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram607_run0 0 0 3 7 (-22112221893231) true).map Grid.toRows)
private def box27686_24_gram607_right : Option (Grid 12) := box27686_24_gram607_rightRows.map Grid.ofRows
private theorem box27686_24_gram607_right_eq : splitChild? row27686Orientation.signs box27686_24_gram607_run0 0 0 3 7 (-22112221893231) true = box27686_24_gram607_right := by decide +kernel

private def box27686_24_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram607_left.bind (run row27686Orientation.signs 32 0x529692a396739573a273527376929562635276326371973132a0a9409740961061a592a390a3a2735273a65363526052a031403132a0a940a2735273a0739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram608_run0 : Option (Grid 12) := box27686_24_gram608_run0Rows.map Grid.ofRows
private theorem box27686_24_gram608_run0_eq : (box27686_24_gram607_left.bind (run row27686Orientation.signs 32 0x529692a396739573a273527376929562635276326371973132a0a9409740961061a592a390a3a2735273a65363526052a031403132a0a940a2735273a0739143a371537143717031)) = box27686_24_gram608_run0 := by decide +kernel

private def box27686_24_gram608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram608_run0.bind (run row27686Orientation.signs 4 0x529692a396739573))).map Grid.toRows)
private def box27686_24_gram608_run32 : Option (Grid 12) := box27686_24_gram608_run32Rows.map Grid.ofRows
private theorem box27686_24_gram608_run32_eq : (box27686_24_gram608_run0.bind (run row27686Orientation.signs 4 0x529692a396739573)) = box27686_24_gram608_run32 := by decide +kernel

private theorem box27686_24_gram608_run : box27686_24_gram607_left.bind (run row27686Orientation.signs 36 0x529692a396739573a273527376929562635276326371973132a0a9409740961061a592a390a3a2735273a65363526052a031403132a0a940a2735273a0739143a371537143717031) = box27686_24_gram608_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x529692a396739573a273527376929562635276326371973132a0a9409740961061a592a390a3a2735273a65363526052a031403132a0a940a2735273a0739143a371537143717031 box27686_24_gram608_run0_eq (box27686_24_gram608_run32_eq)

def box27686_24_gram608 : Tree 12 := .close 36 0x529692a396739573a273527376929562635276326371973132a0a9409740961061a592a390a3a2735273a65363526052a031403132a0a940a2735273a0739143a371537143717031
private theorem box27686_24_gram608_checked : box27686_24_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram607_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram608_run (by decide +kernel)

private def box27686_24_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram607_right.bind (run row27686Orientation.signs 24 0x529696a5a6939562635296b89873862132a0974086b987a396a392a398739573a2738273527381732173a37163717031))).map Grid.toRows)
private def box27686_24_gram609_run0 : Option (Grid 12) := box27686_24_gram609_run0Rows.map Grid.ofRows
private theorem box27686_24_gram609_run0_eq : (box27686_24_gram607_right.bind (run row27686Orientation.signs 24 0x529696a5a6939562635296b89873862132a0974086b987a396a392a398739573a2738273527381732173a37163717031)) = box27686_24_gram609_run0 := by decide +kernel

private theorem box27686_24_gram609_run : box27686_24_gram607_right.bind (run row27686Orientation.signs 24 0x529696a5a6939562635296b89873862132a0974086b987a396a392a398739573a2738273527381732173a37163717031) = box27686_24_gram609_run0 :=
  box27686_24_gram609_run0_eq

def box27686_24_gram609 : Tree 12 := .close 24 0x529696a5a6939562635296b89873862132a0974086b987a396a392a398739573a2738273527381732173a37163717031
private theorem box27686_24_gram609_checked : box27686_24_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram607_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram609_run (by decide +kernel)

def box27686_24_gram607 : Tree 12 := .split 31 0x9610a67563526052763261a55273a653635232a090a3a2735273973132a0a94090a3a27332a0a940914090a3a273a041504132a0a94087a175a1a471a031 3 7 (-22112221893231) box27686_24_gram608 box27686_24_gram609
private theorem box27686_24_gram607_checked : box27686_24_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram606_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram607_run box27686_24_gram607_left_eq box27686_24_gram607_right_eq box27686_24_gram608_checked box27686_24_gram609_checked

private def box27686_24_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram606_right.bind (run row27686Orientation.signs 29 0x529696a5a6935273a65395439562635275a1547163715371437196a092a032a0a940a67571a390a3a983a973a273527375a173a1a471a371a031))).map Grid.toRows)
private def box27686_24_gram610_run0 : Option (Grid 12) := box27686_24_gram610_run0Rows.map Grid.ofRows
private theorem box27686_24_gram610_run0_eq : (box27686_24_gram606_right.bind (run row27686Orientation.signs 29 0x529696a5a6935273a65395439562635275a1547163715371437196a092a032a0a940a67571a390a3a983a973a273527375a173a1a471a371a031)) = box27686_24_gram610_run0 := by decide +kernel

private theorem box27686_24_gram610_run : box27686_24_gram606_right.bind (run row27686Orientation.signs 29 0x529696a5a6935273a65395439562635275a1547163715371437196a092a032a0a940a67571a390a3a983a973a273527375a173a1a471a371a031) = box27686_24_gram610_run0 :=
  box27686_24_gram610_run0_eq

def box27686_24_gram610 : Tree 12 := .close 29 0x529696a5a6935273a65395439562635275a1547163715371437196a092a032a0a940a67571a390a3a983a973a273527375a173a1a471a371a031
private theorem box27686_24_gram610_checked : box27686_24_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram606_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram610_run (by decide +kernel)

def box27686_24_gram606 : Tree 12 := .split 26 0x605232a09840974080a3a2735273807384719741a031503140313270914087a375a390a38493a983a0739143a371537143717031 1 10 (151237100167742) box27686_24_gram607 box27686_24_gram610
private theorem box27686_24_gram606_checked : box27686_24_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram605_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram606_run box27686_24_gram606_left_eq box27686_24_gram606_right_eq box27686_24_gram607_checked box27686_24_gram610_checked

private def box27686_24_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram605_right.bind (run row27686Orientation.signs 32 0x92659574527397539562961061a592a390a3a6936352605232a0a940961061a590a350a3a2735273a65363526052a47154716371a031503132a0a94075a352a3a2735273a173a0739143a471a3715371437170313210))).map Grid.toRows)
private def box27686_24_gram611_run0 : Option (Grid 12) := box27686_24_gram611_run0Rows.map Grid.ofRows
private theorem box27686_24_gram611_run0_eq : (box27686_24_gram605_right.bind (run row27686Orientation.signs 32 0x92659574527397539562961061a592a390a3a6936352605232a0a940961061a590a350a3a2735273a65363526052a47154716371a031503132a0a94075a352a3a2735273a173a0739143a471a3715371437170313210)) = box27686_24_gram611_run0 := by decide +kernel

private def box27686_24_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram611_run0.bind (run row27686Orientation.signs 11 0x92659574527397539562961061a592a390a3a6936352))).map Grid.toRows)
private def box27686_24_gram611_run32 : Option (Grid 12) := box27686_24_gram611_run32Rows.map Grid.ofRows
private theorem box27686_24_gram611_run32_eq : (box27686_24_gram611_run0.bind (run row27686Orientation.signs 11 0x92659574527397539562961061a592a390a3a6936352)) = box27686_24_gram611_run32 := by decide +kernel

private theorem box27686_24_gram611_run : box27686_24_gram605_right.bind (run row27686Orientation.signs 43 0x92659574527397539562961061a592a390a3a6936352605232a0a940961061a590a350a3a2735273a65363526052a47154716371a031503132a0a94075a352a3a2735273a173a0739143a471a3715371437170313210) = box27686_24_gram611_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x92659574527397539562961061a592a390a3a6936352605232a0a940961061a590a350a3a2735273a65363526052a47154716371a031503132a0a94075a352a3a2735273a173a0739143a471a3715371437170313210 box27686_24_gram611_run0_eq (box27686_24_gram611_run32_eq)

def box27686_24_gram611 : Tree 12 := .close 43 0x92659574527397539562961061a592a390a3a6936352605232a0a940961061a590a350a3a2735273a65363526052a47154716371a031503132a0a94075a352a3a2735273a173a0739143a471a3715371437170313210
private theorem box27686_24_gram611_checked : box27686_24_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram605_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram611_run (by decide +kernel)

def box27686_24_gram605 : Tree 12 := .split 25 0xa940213063203210217360522130321050312130527321739853954354715371a0314031327075a3a073a371537143717031 1 7 (-83406183512807) box27686_24_gram606 box27686_24_gram611
private theorem box27686_24_gram605_checked : box27686_24_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram604_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram605_run box27686_24_gram605_left_eq box27686_24_gram605_right_eq box27686_24_gram606_checked box27686_24_gram611_checked

private theorem box27686_24_gram612_run : box27686_24_gram604_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram604_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram604_right

private def box27686_24_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram604_right 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram612_left : Option (Grid 12) := box27686_24_gram612_leftRows.map Grid.ofRows
private theorem box27686_24_gram612_left_eq : splitChild? row27686Orientation.signs box27686_24_gram604_right 0 0 1 7 (-83406183512807) false = box27686_24_gram612_left := by decide +kernel

private def box27686_24_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram604_right 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram612_right : Option (Grid 12) := box27686_24_gram612_rightRows.map Grid.ofRows
private theorem box27686_24_gram612_right_eq : splitChild? row27686Orientation.signs box27686_24_gram604_right 0 0 1 7 (-83406183512807) true = box27686_24_gram612_right := by decide +kernel

private def box27686_24_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram612_left.bind (run row27686Orientation.signs 14 0x63206052527340313270a0735073985395435471a371537143717031))).map Grid.toRows)
private def box27686_24_gram613_run0 : Option (Grid 12) := box27686_24_gram613_run0Rows.map Grid.ofRows
private theorem box27686_24_gram613_run0_eq : (box27686_24_gram612_left.bind (run row27686Orientation.signs 14 0x63206052527340313270a0735073985395435471a371537143717031)) = box27686_24_gram613_run0 := by decide +kernel

private theorem box27686_24_gram613_run : box27686_24_gram612_left.bind (run row27686Orientation.signs 14 0x63206052527340313270a0735073985395435471a371537143717031) = box27686_24_gram613_run0 :=
  box27686_24_gram613_run0_eq

private def box27686_24_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram613_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram613_left : Option (Grid 12) := box27686_24_gram613_leftRows.map Grid.ofRows
private theorem box27686_24_gram613_left_eq : splitChild? row27686Orientation.signs box27686_24_gram613_run0 0 0 1 10 (151587809946824) false = box27686_24_gram613_left := by decide +kernel

private def box27686_24_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram613_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram613_right : Option (Grid 12) := box27686_24_gram613_rightRows.map Grid.ofRows
private theorem box27686_24_gram613_right_eq : splitChild? row27686Orientation.signs box27686_24_gram613_run0 0 0 1 10 (151587809946824) true = box27686_24_gram613_right := by decide +kernel

private def box27686_24_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram613_left.bind (run row27686Orientation.signs 10 0xa9409840847187a380a3849387a175a1a471a031))).map Grid.toRows)
private def box27686_24_gram614_run0 : Option (Grid 12) := box27686_24_gram614_run0Rows.map Grid.ofRows
private theorem box27686_24_gram614_run0_eq : (box27686_24_gram613_left.bind (run row27686Orientation.signs 10 0xa9409840847187a380a3849387a175a1a471a031)) = box27686_24_gram614_run0 := by decide +kernel

private theorem box27686_24_gram614_run : box27686_24_gram613_left.bind (run row27686Orientation.signs 10 0xa9409840847187a380a3849387a175a1a471a031) = box27686_24_gram614_run0 :=
  box27686_24_gram614_run0_eq

private def box27686_24_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram614_run0 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram614_left : Option (Grid 12) := box27686_24_gram614_leftRows.map Grid.ofRows
private theorem box27686_24_gram614_left_eq : splitChild? row27686Orientation.signs box27686_24_gram614_run0 0 0 3 7 (-10290783233313) false = box27686_24_gram614_left := by decide +kernel

private def box27686_24_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram614_run0 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram614_right : Option (Grid 12) := box27686_24_gram614_rightRows.map Grid.ofRows
private theorem box27686_24_gram614_right_eq : splitChild? row27686Orientation.signs box27686_24_gram614_run0 0 0 3 7 (-10290783233313) true = box27686_24_gram614_right := by decide +kernel

private def box27686_24_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram614_left.bind (run row27686Orientation.signs 32 0x529696a5a693956263526371a94096b886b996b88621961086b961a592a390a39573a2738273527381732173a6536352605232a0a940961061a590a39873a2735273a6536352605287a132a0a9409740a273527381735371a051503140313270984097a387a375a390a38493a07350739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram615_run0 : Option (Grid 12) := box27686_24_gram615_run0Rows.map Grid.ofRows
private theorem box27686_24_gram615_run0_eq : (box27686_24_gram614_left.bind (run row27686Orientation.signs 32 0x529696a5a693956263526371a94096b886b996b88621961086b961a592a390a39573a2738273527381732173a6536352605232a0a940961061a590a39873a2735273a6536352605287a132a0a9409740a273527381735371a051503140313270984097a387a375a390a38493a07350739143a371537143717031)) = box27686_24_gram615_run0 := by decide +kernel

private def box27686_24_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram615_run0.bind (run row27686Orientation.signs 29 0x529696a5a693956263526371a94096b886b996b88621961086b961a592a390a39573a2738273527381732173a6536352605232a0a940961061a5))).map Grid.toRows)
private def box27686_24_gram615_run32 : Option (Grid 12) := box27686_24_gram615_run32Rows.map Grid.ofRows
private theorem box27686_24_gram615_run32_eq : (box27686_24_gram615_run0.bind (run row27686Orientation.signs 29 0x529696a5a693956263526371a94096b886b996b88621961086b961a592a390a39573a2738273527381732173a6536352605232a0a940961061a5)) = box27686_24_gram615_run32 := by decide +kernel

private theorem box27686_24_gram615_run : box27686_24_gram614_left.bind (run row27686Orientation.signs 61 0x529696a5a693956263526371a94096b886b996b88621961086b961a592a390a39573a2738273527381732173a6536352605232a0a940961061a590a39873a2735273a6536352605287a132a0a9409740a273527381735371a051503140313270984097a387a375a390a38493a07350739143a371537143717031) = box27686_24_gram615_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x529696a5a693956263526371a94096b886b996b88621961086b961a592a390a39573a2738273527381732173a6536352605232a0a940961061a590a39873a2735273a6536352605287a132a0a9409740a273527381735371a051503140313270984097a387a375a390a38493a07350739143a371537143717031 box27686_24_gram615_run0_eq (box27686_24_gram615_run32_eq)

def box27686_24_gram615 : Tree 12 := .close 61 0x529696a5a693956263526371a94096b886b996b88621961086b961a592a390a39573a2738273527381732173a6536352605232a0a940961061a590a39873a2735273a6536352605287a132a0a9409740a273527381735371a051503140313270984097a387a375a390a38493a07350739143a371537143717031
private theorem box27686_24_gram615_checked : box27686_24_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram614_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram615_run (by decide +kernel)

private def box27686_24_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram614_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a590a3a621a94061a59873a6536352605287a15031974090a3a27382735273817321735371a05140313270a940984097a387a375a390a38493a073807350739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram616_run0 : Option (Grid 12) := box27686_24_gram616_run0Rows.map Grid.ofRows
private theorem box27686_24_gram616_run0_eq : (box27686_24_gram614_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a590a3a621a94061a59873a6536352605287a15031974090a3a27382735273817321735371a05140313270a940984097a387a375a390a38493a073807350739143a371537143717031)) = box27686_24_gram616_run0 := by decide +kernel

private def box27686_24_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram616_run0.bind (run row27686Orientation.signs 11 0x61a5a62161a5a62161a5a62161a590a3a621a94061a5))).map Grid.toRows)
private def box27686_24_gram616_run32 : Option (Grid 12) := box27686_24_gram616_run32Rows.map Grid.ofRows
private theorem box27686_24_gram616_run32_eq : (box27686_24_gram616_run0.bind (run row27686Orientation.signs 11 0x61a5a62161a5a62161a5a62161a590a3a621a94061a5)) = box27686_24_gram616_run32 := by decide +kernel

private theorem box27686_24_gram616_run : box27686_24_gram614_right.bind (run row27686Orientation.signs 43 0x61a5a62161a5a62161a5a62161a590a3a621a94061a59873a6536352605287a15031974090a3a27382735273817321735371a05140313270a940984097a387a375a390a38493a073807350739143a371537143717031) = box27686_24_gram616_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a5a62161a5a62161a5a62161a590a3a621a94061a59873a6536352605287a15031974090a3a27382735273817321735371a05140313270a940984097a387a375a390a38493a073807350739143a371537143717031 box27686_24_gram616_run0_eq (box27686_24_gram616_run32_eq)

private def box27686_24_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram616_run32 0 0 1 7 (-89087985715642) false).map Grid.toRows)
private def box27686_24_gram616_left : Option (Grid 12) := box27686_24_gram616_leftRows.map Grid.ofRows
private theorem box27686_24_gram616_left_eq : splitChild? row27686Orientation.signs box27686_24_gram616_run32 0 0 1 7 (-89087985715642) false = box27686_24_gram616_left := by decide +kernel

private def box27686_24_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram616_run32 0 0 1 7 (-89087985715642) true).map Grid.toRows)
private def box27686_24_gram616_right : Option (Grid 12) := box27686_24_gram616_rightRows.map Grid.ofRows
private theorem box27686_24_gram616_right_eq : splitChild? row27686Orientation.signs box27686_24_gram616_run32 0 0 1 7 (-89087985715642) true = box27686_24_gram616_right := by decide +kernel

private def box27686_24_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram616_left.bind (run row27686Orientation.signs 32 0x769396739753956263527691967153717621632192a09740914096b861a575a390a398735273217353714031a62186213270a940974086b961a587a375a390a3a27381732173a073a65376539143635275a1a471a3715371437170319610))).map Grid.toRows)
private def box27686_24_gram617_run0 : Option (Grid 12) := box27686_24_gram617_run0Rows.map Grid.ofRows
private theorem box27686_24_gram617_run0_eq : (box27686_24_gram616_left.bind (run row27686Orientation.signs 32 0x769396739753956263527691967153717621632192a09740914096b861a575a390a398735273217353714031a62186213270a940974086b961a587a375a390a3a27381732173a073a65376539143635275a1a471a3715371437170319610)) = box27686_24_gram617_run0 := by decide +kernel

private def box27686_24_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram617_run0.bind (run row27686Orientation.signs 15 0x769396739753956263527691967153717621632192a09740914096b861a5))).map Grid.toRows)
private def box27686_24_gram617_run32 : Option (Grid 12) := box27686_24_gram617_run32Rows.map Grid.ofRows
private theorem box27686_24_gram617_run32_eq : (box27686_24_gram617_run0.bind (run row27686Orientation.signs 15 0x769396739753956263527691967153717621632192a09740914096b861a5)) = box27686_24_gram617_run32 := by decide +kernel

private theorem box27686_24_gram617_run : box27686_24_gram616_left.bind (run row27686Orientation.signs 47 0x769396739753956263527691967153717621632192a09740914096b861a575a390a398735273217353714031a62186213270a940974086b961a587a375a390a3a27381732173a073a65376539143635275a1a471a3715371437170319610) = box27686_24_gram617_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x769396739753956263527691967153717621632192a09740914096b861a575a390a398735273217353714031a62186213270a940974086b961a587a375a390a3a27381732173a073a65376539143635275a1a471a3715371437170319610 box27686_24_gram617_run0_eq (box27686_24_gram617_run32_eq)

def box27686_24_gram617 : Tree 12 := .close 47 0x769396739753956263527691967153717621632192a09740914096b861a575a390a398735273217353714031a62186213270a940974086b961a587a375a390a3a27381732173a073a65376539143635275a1a471a3715371437170319610
private theorem box27686_24_gram617_checked : box27686_24_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram616_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram617_run (by decide +kernel)

private def box27686_24_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram616_right.bind (run row27686Orientation.signs 23 0x529696a592a3a6935273954363523270a940954096105273a0735073914375a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_24_gram618_run0 : Option (Grid 12) := box27686_24_gram618_run0Rows.map Grid.ofRows
private theorem box27686_24_gram618_run0_eq : (box27686_24_gram616_right.bind (run row27686Orientation.signs 23 0x529696a592a3a6935273954363523270a940954096105273a0735073914375a1a4715471a3716371537143717031)) = box27686_24_gram618_run0 := by decide +kernel

private theorem box27686_24_gram618_run : box27686_24_gram616_right.bind (run row27686Orientation.signs 23 0x529696a592a3a6935273954363523270a940954096105273a0735073914375a1a4715471a3716371537143717031) = box27686_24_gram618_run0 :=
  box27686_24_gram618_run0_eq

def box27686_24_gram618 : Tree 12 := .close 23 0x529696a592a3a6935273954363523270a940954096105273a0735073914375a1a4715471a3716371537143717031
private theorem box27686_24_gram618_checked : box27686_24_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram616_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram618_run (by decide +kernel)

def box27686_24_gram616 : Tree 12 := .split 43 0x61a5a62161a5a62161a5a62161a590a3a621a94061a59873a6536352605287a15031974090a3a27382735273817321735371a05140313270a940984097a387a375a390a38493a073807350739143a371537143717031 1 7 (-89087985715642) box27686_24_gram617 box27686_24_gram618
private theorem box27686_24_gram616_checked : box27686_24_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram614_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram616_run box27686_24_gram616_left_eq box27686_24_gram616_right_eq box27686_24_gram617_checked box27686_24_gram618_checked

def box27686_24_gram614 : Tree 12 := .split 10 0xa9409840847187a380a3849387a175a1a471a031 3 7 (-10290783233313) box27686_24_gram615 box27686_24_gram616
private theorem box27686_24_gram614_checked : box27686_24_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram613_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram614_run box27686_24_gram614_left_eq box27686_24_gram614_right_eq box27686_24_gram615_checked box27686_24_gram616_checked

private def box27686_24_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram613_right.bind (run row27686Orientation.signs 32 0x529696a59574a6935273a953975395629652635296a092a032a09540a67592a390a350a3a2735273a65395626052763254715371a03192a032a0a94075a390a3a273527363525371a341a03132a0a940a273527375a1a471a371a031))).map Grid.toRows)
private def box27686_24_gram619_run0 : Option (Grid 12) := box27686_24_gram619_run0Rows.map Grid.ofRows
private theorem box27686_24_gram619_run0_eq : (box27686_24_gram613_right.bind (run row27686Orientation.signs 32 0x529696a59574a6935273a953975395629652635296a092a032a09540a67592a390a350a3a2735273a65395626052763254715371a03192a032a0a94075a390a3a273527363525371a341a03132a0a940a273527375a1a471a371a031)) = box27686_24_gram619_run0 := by decide +kernel

private def box27686_24_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram619_run0.bind (run row27686Orientation.signs 14 0x529696a59574a6935273a953975395629652635296a092a032a09540))).map Grid.toRows)
private def box27686_24_gram619_run32 : Option (Grid 12) := box27686_24_gram619_run32Rows.map Grid.ofRows
private theorem box27686_24_gram619_run32_eq : (box27686_24_gram619_run0.bind (run row27686Orientation.signs 14 0x529696a59574a6935273a953975395629652635296a092a032a09540)) = box27686_24_gram619_run32 := by decide +kernel

private theorem box27686_24_gram619_run : box27686_24_gram613_right.bind (run row27686Orientation.signs 46 0x529696a59574a6935273a953975395629652635296a092a032a09540a67592a390a350a3a2735273a65395626052763254715371a03192a032a0a94075a390a3a273527363525371a341a03132a0a940a273527375a1a471a371a031) = box27686_24_gram619_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x529696a59574a6935273a953975395629652635296a092a032a09540a67592a390a350a3a2735273a65395626052763254715371a03192a032a0a94075a390a3a273527363525371a341a03132a0a940a273527375a1a471a371a031 box27686_24_gram619_run0_eq (box27686_24_gram619_run32_eq)

def box27686_24_gram619 : Tree 12 := .close 46 0x529696a59574a6935273a953975395629652635296a092a032a09540a67592a390a350a3a2735273a65395626052763254715371a03192a032a0a94075a390a3a273527363525371a341a03132a0a940a273527375a1a471a371a031
private theorem box27686_24_gram619_checked : box27686_24_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram613_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram619_run (by decide +kernel)

def box27686_24_gram613 : Tree 12 := .split 14 0x63206052527340313270a0735073985395435471a371537143717031 1 10 (151587809946824) box27686_24_gram614 box27686_24_gram619
private theorem box27686_24_gram613_checked : box27686_24_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram612_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram613_run box27686_24_gram613_left_eq box27686_24_gram613_right_eq box27686_24_gram614_checked box27686_24_gram619_checked

private def box27686_24_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram612_right.bind (run row27686Orientation.signs 21 0x84936052a94052739853954363728571a471547150314031327087a375a3a173a073a371537143717031))).map Grid.toRows)
private def box27686_24_gram620_run0 : Option (Grid 12) := box27686_24_gram620_run0Rows.map Grid.ofRows
private theorem box27686_24_gram620_run0_eq : (box27686_24_gram612_right.bind (run row27686Orientation.signs 21 0x84936052a94052739853954363728571a471547150314031327087a375a3a173a073a371537143717031)) = box27686_24_gram620_run0 := by decide +kernel

private theorem box27686_24_gram620_run : box27686_24_gram612_right.bind (run row27686Orientation.signs 21 0x84936052a94052739853954363728571a471547150314031327087a375a3a173a073a371537143717031) = box27686_24_gram620_run0 :=
  box27686_24_gram620_run0_eq

private def box27686_24_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram620_run0 0 0 1 10 (150331285760058) false).map Grid.toRows)
private def box27686_24_gram620_left : Option (Grid 12) := box27686_24_gram620_leftRows.map Grid.ofRows
private theorem box27686_24_gram620_left_eq : splitChild? row27686Orientation.signs box27686_24_gram620_run0 0 0 1 10 (150331285760058) false = box27686_24_gram620_left := by decide +kernel

private def box27686_24_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram620_run0 0 0 1 10 (150331285760058) true).map Grid.toRows)
private def box27686_24_gram620_right : Option (Grid 12) := box27686_24_gram620_rightRows.map Grid.ofRows
private theorem box27686_24_gram620_right_eq : splitChild? row27686Orientation.signs box27686_24_gram620_run0 0 0 1 10 (150331285760058) true = box27686_24_gram620_right := by decide +kernel

private def box27686_24_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram620_left.bind (run row27686Orientation.signs 32 0x9562a67596a376326371a675a6536352763232a092a3a2735273635232a0a94090a3a273527332a0a940984090a38493a27332a0a940984090a38493a273807387a184715471705196a0a9409840a67590a380a381738073507387a175a1a471a031))).map Grid.toRows)
private def box27686_24_gram621_run0 : Option (Grid 12) := box27686_24_gram621_run0Rows.map Grid.ofRows
private theorem box27686_24_gram621_run0_eq : (box27686_24_gram620_left.bind (run row27686Orientation.signs 32 0x9562a67596a376326371a675a6536352763232a092a3a2735273635232a0a94090a3a273527332a0a940984090a38493a27332a0a940984090a38493a273807387a184715471705196a0a9409840a67590a380a381738073507387a175a1a471a031)) = box27686_24_gram621_run0 := by decide +kernel

private def box27686_24_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram621_run0.bind (run row27686Orientation.signs 17 0x9562a67596a376326371a675a6536352763232a092a3a2735273635232a0a94090a3))).map Grid.toRows)
private def box27686_24_gram621_run32 : Option (Grid 12) := box27686_24_gram621_run32Rows.map Grid.ofRows
private theorem box27686_24_gram621_run32_eq : (box27686_24_gram621_run0.bind (run row27686Orientation.signs 17 0x9562a67596a376326371a675a6536352763232a092a3a2735273635232a0a94090a3)) = box27686_24_gram621_run32 := by decide +kernel

private theorem box27686_24_gram621_run : box27686_24_gram620_left.bind (run row27686Orientation.signs 49 0x9562a67596a376326371a675a6536352763232a092a3a2735273635232a0a94090a3a273527332a0a940984090a38493a27332a0a940984090a38493a273807387a184715471705196a0a9409840a67590a380a381738073507387a175a1a471a031) = box27686_24_gram621_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x9562a67596a376326371a675a6536352763232a092a3a2735273635232a0a94090a3a273527332a0a940984090a38493a27332a0a940984090a38493a273807387a184715471705196a0a9409840a67590a380a381738073507387a175a1a471a031 box27686_24_gram621_run0_eq (box27686_24_gram621_run32_eq)

private def box27686_24_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram621_run32 0 0 3 7 (-10290783233313) false).map Grid.toRows)
private def box27686_24_gram621_left : Option (Grid 12) := box27686_24_gram621_leftRows.map Grid.ofRows
private theorem box27686_24_gram621_left_eq : splitChild? row27686Orientation.signs box27686_24_gram621_run32 0 0 3 7 (-10290783233313) false = box27686_24_gram621_left := by decide +kernel

private def box27686_24_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram621_run32 0 0 3 7 (-10290783233313) true).map Grid.toRows)
private def box27686_24_gram621_right : Option (Grid 12) := box27686_24_gram621_rightRows.map Grid.ofRows
private theorem box27686_24_gram621_right_eq : splitChild? row27686Orientation.signs box27686_24_gram621_run32 0 0 3 7 (-10290783233313) true = box27686_24_gram621_right := by decide +kernel

private def box27686_24_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram621_left.bind (run row27686Orientation.signs 25 0x529696a5957475a392a3a693a2735273a953975395629652635232a0a940954092a390a3a2735273a0735073a37153717031))).map Grid.toRows)
private def box27686_24_gram622_run0 : Option (Grid 12) := box27686_24_gram622_run0Rows.map Grid.ofRows
private theorem box27686_24_gram622_run0_eq : (box27686_24_gram621_left.bind (run row27686Orientation.signs 25 0x529696a5957475a392a3a693a2735273a953975395629652635232a0a940954092a390a3a2735273a0735073a37153717031)) = box27686_24_gram622_run0 := by decide +kernel

private theorem box27686_24_gram622_run : box27686_24_gram621_left.bind (run row27686Orientation.signs 25 0x529696a5957475a392a3a693a2735273a953975395629652635232a0a940954092a390a3a2735273a0735073a37153717031) = box27686_24_gram622_run0 :=
  box27686_24_gram622_run0_eq

def box27686_24_gram622 : Tree 12 := .close 25 0x529696a5957475a392a3a693a2735273a953975395629652635232a0a940954092a390a3a2735273a0735073a37153717031
private theorem box27686_24_gram622_checked : box27686_24_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram621_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram622_run (by decide +kernel)

private def box27686_24_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram621_right.bind (run row27686Orientation.signs 32 0xa971a9619761a6517651762176a0a69061909160a9409140961060a996b898b661a5a67590a3a69398732173a953975395629652635260527632a0314031862132a0a940954086b961a597a387a396a375a392a390a3a693a2738273527381732173a07350739143a371637143717031))).map Grid.toRows)
private def box27686_24_gram623_run0 : Option (Grid 12) := box27686_24_gram623_run0Rows.map Grid.ofRows
private theorem box27686_24_gram623_run0_eq : (box27686_24_gram621_right.bind (run row27686Orientation.signs 32 0xa971a9619761a6517651762176a0a69061909160a9409140961060a996b898b661a5a67590a3a69398732173a953975395629652635260527632a0314031862132a0a940954086b961a597a387a396a375a392a390a3a693a2738273527381732173a07350739143a371637143717031)) = box27686_24_gram623_run0 := by decide +kernel

private def box27686_24_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram623_run0.bind (run row27686Orientation.signs 24 0xa971a9619761a6517651762176a0a69061909160a9409140961060a996b898b661a5a67590a3a69398732173a9539753))).map Grid.toRows)
private def box27686_24_gram623_run32 : Option (Grid 12) := box27686_24_gram623_run32Rows.map Grid.ofRows
private theorem box27686_24_gram623_run32_eq : (box27686_24_gram623_run0.bind (run row27686Orientation.signs 24 0xa971a9619761a6517651762176a0a69061909160a9409140961060a996b898b661a5a67590a3a69398732173a9539753)) = box27686_24_gram623_run32 := by decide +kernel

private theorem box27686_24_gram623_run : box27686_24_gram621_right.bind (run row27686Orientation.signs 56 0xa971a9619761a6517651762176a0a69061909160a9409140961060a996b898b661a5a67590a3a69398732173a953975395629652635260527632a0314031862132a0a940954086b961a597a387a396a375a392a390a3a693a2738273527381732173a07350739143a371637143717031) = box27686_24_gram623_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa971a9619761a6517651762176a0a69061909160a9409140961060a996b898b661a5a67590a3a69398732173a953975395629652635260527632a0314031862132a0a940954086b961a597a387a396a375a392a390a3a693a2738273527381732173a07350739143a371637143717031 box27686_24_gram623_run0_eq (box27686_24_gram623_run32_eq)

def box27686_24_gram623 : Tree 12 := .close 56 0xa971a9619761a6517651762176a0a69061909160a9409140961060a996b898b661a5a67590a3a69398732173a953975395629652635260527632a0314031862132a0a940954086b961a597a387a396a375a392a390a3a693a2738273527381732173a07350739143a371637143717031
private theorem box27686_24_gram623_checked : box27686_24_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram621_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram623_run (by decide +kernel)

def box27686_24_gram621 : Tree 12 := .split 49 0x9562a67596a376326371a675a6536352763232a092a3a2735273635232a0a94090a3a273527332a0a940984090a38493a27332a0a940984090a38493a273807387a184715471705196a0a9409840a67590a380a381738073507387a175a1a471a031 3 7 (-10290783233313) box27686_24_gram622 box27686_24_gram623
private theorem box27686_24_gram621_checked : box27686_24_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram620_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram621_run box27686_24_gram621_left_eq box27686_24_gram621_right_eq box27686_24_gram622_checked box27686_24_gram623_checked

private def box27686_24_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram620_right.bind (run row27686Orientation.signs 27 0x9265957452739753956296525471537196a092a032a0a9409540a675957497a375a371a390a350a3a273527375a173a1a471a371a031))).map Grid.toRows)
private def box27686_24_gram624_run0 : Option (Grid 12) := box27686_24_gram624_run0Rows.map Grid.ofRows
private theorem box27686_24_gram624_run0_eq : (box27686_24_gram620_right.bind (run row27686Orientation.signs 27 0x9265957452739753956296525471537196a092a032a0a9409540a675957497a375a371a390a350a3a273527375a173a1a471a371a031)) = box27686_24_gram624_run0 := by decide +kernel

private theorem box27686_24_gram624_run : box27686_24_gram620_right.bind (run row27686Orientation.signs 27 0x9265957452739753956296525471537196a092a032a0a9409540a675957497a375a371a390a350a3a273527375a173a1a471a371a031) = box27686_24_gram624_run0 :=
  box27686_24_gram624_run0_eq

def box27686_24_gram624 : Tree 12 := .close 27 0x9265957452739753956296525471537196a092a032a0a9409540a675957497a375a371a390a350a3a273527375a173a1a471a371a031
private theorem box27686_24_gram624_checked : box27686_24_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram620_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram624_run (by decide +kernel)

def box27686_24_gram620 : Tree 12 := .split 21 0x84936052a94052739853954363728571a471547150314031327087a375a3a173a073a371537143717031 1 10 (150331285760058) box27686_24_gram621 box27686_24_gram624
private theorem box27686_24_gram620_checked : box27686_24_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram612_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram620_run box27686_24_gram620_left_eq box27686_24_gram620_right_eq box27686_24_gram621_checked box27686_24_gram624_checked

def box27686_24_gram612 : Tree 12 := .split 0 0x0 1 7 (-83406183512807) box27686_24_gram613 box27686_24_gram620
private theorem box27686_24_gram612_checked : box27686_24_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram604_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram612_run box27686_24_gram612_left_eq box27686_24_gram612_right_eq box27686_24_gram613_checked box27686_24_gram620_checked

def box27686_24_gram604 : Tree 12 := .split 3 0x75a1a471a931 3 7 (-16201502563272) box27686_24_gram605 box27686_24_gram612
theorem box27686_24_gram604_checked : box27686_24_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram560_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram604_run box27686_24_gram604_left_eq box27686_24_gram604_right_eq box27686_24_gram605_checked box27686_24_gram612_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
