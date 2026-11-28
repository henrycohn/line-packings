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
private def box27686_27_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1591_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_27_gram1592_run0 : Option (Grid 12) := box27686_27_gram1592_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1592_run0_eq : (box27686_27_gram1591_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_27_gram1592_run0 := by decide +kernel

private theorem box27686_27_gram1592_run : box27686_27_gram1591_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_27_gram1592_run0 :=
  box27686_27_gram1592_run0_eq

private def box27686_27_gram1592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1592_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1592_left : Option (Grid 12) := box27686_27_gram1592_leftRows.map Grid.ofRows
private theorem box27686_27_gram1592_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1592_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1592_left := by decide +kernel

private def box27686_27_gram1592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1592_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1592_right : Option (Grid 12) := box27686_27_gram1592_rightRows.map Grid.ofRows
private theorem box27686_27_gram1592_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1592_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1592_right := by decide +kernel

private def box27686_27_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1592_left.bind (run row27686Orientation.signs 12 0x984084a0807387a1403184a743a7a07375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1593_run0 : Option (Grid 12) := box27686_27_gram1593_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1593_run0_eq : (box27686_27_gram1592_left.bind (run row27686Orientation.signs 12 0x984084a0807387a1403184a743a7a07375a1a471a3717031)) = box27686_27_gram1593_run0 := by decide +kernel

private theorem box27686_27_gram1593_run : box27686_27_gram1592_left.bind (run row27686Orientation.signs 12 0x984084a0807387a1403184a743a7a07375a1a471a3717031) = box27686_27_gram1593_run0 :=
  box27686_27_gram1593_run0_eq

private def box27686_27_gram1593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1593_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram1593_left : Option (Grid 12) := box27686_27_gram1593_leftRows.map Grid.ofRows
private theorem box27686_27_gram1593_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1593_run0 0 0 3 7 (85303353836932) false = box27686_27_gram1593_left := by decide +kernel

private def box27686_27_gram1593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1593_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram1593_right : Option (Grid 12) := box27686_27_gram1593_rightRows.map Grid.ofRows
private theorem box27686_27_gram1593_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1593_run0 0 0 3 7 (85303353836932) true = box27686_27_gram1593_right := by decide +kernel

private def box27686_27_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1593_left.bind (run row27686Orientation.signs 11 0x81932173637232707653914363725371437170313270))).map Grid.toRows)
private def box27686_27_gram1594_run0 : Option (Grid 12) := box27686_27_gram1594_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1594_run0_eq : (box27686_27_gram1593_left.bind (run row27686Orientation.signs 11 0x81932173637232707653914363725371437170313270)) = box27686_27_gram1594_run0 := by decide +kernel

private theorem box27686_27_gram1594_run : box27686_27_gram1593_left.bind (run row27686Orientation.signs 11 0x81932173637232707653914363725371437170313270) = box27686_27_gram1594_run0 :=
  box27686_27_gram1594_run0_eq

private def box27686_27_gram1594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1594_run0 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1594_left : Option (Grid 12) := box27686_27_gram1594_leftRows.map Grid.ofRows
private theorem box27686_27_gram1594_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1594_run0 0 0 1 10 (101651607059009) false = box27686_27_gram1594_left := by decide +kernel

private def box27686_27_gram1594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1594_run0 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1594_right : Option (Grid 12) := box27686_27_gram1594_rightRows.map Grid.ofRows
private theorem box27686_27_gram1594_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1594_run0 0 0 1 10 (101651607059009) true = box27686_27_gram1594_right := by decide +kernel

private def box27686_27_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1594_left.bind (run row27686Orientation.signs 32 0x409898b6967597539671867184719541762196b8867561759174978387a185a1854186217621984061a584938193a65376539143635284715371403143a79174978382735273807387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1595_run0 : Option (Grid 12) := box27686_27_gram1595_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1595_run0_eq : (box27686_27_gram1594_left.bind (run row27686Orientation.signs 32 0x409898b6967597539671867184719541762196b8867561759174978387a185a1854186217621984061a584938193a65376539143635284715371403143a79174978382735273807387a175a184a154a1a471a371)) = box27686_27_gram1595_run0 := by decide +kernel

private def box27686_27_gram1595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1595_run0.bind (run row27686Orientation.signs 10 0x409898b6967597539671867184719541762196b8))).map Grid.toRows)
private def box27686_27_gram1595_run32 : Option (Grid 12) := box27686_27_gram1595_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1595_run32_eq : (box27686_27_gram1595_run0.bind (run row27686Orientation.signs 10 0x409898b6967597539671867184719541762196b8)) = box27686_27_gram1595_run32 := by decide +kernel

private theorem box27686_27_gram1595_run : box27686_27_gram1594_left.bind (run row27686Orientation.signs 42 0x409898b6967597539671867184719541762196b8867561759174978387a185a1854186217621984061a584938193a65376539143635284715371403143a79174978382735273807387a175a184a154a1a471a371) = box27686_27_gram1595_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409898b6967597539671867184719541762196b8867561759174978387a185a1854186217621984061a584938193a65376539143635284715371403143a79174978382735273807387a175a184a154a1a471a371 box27686_27_gram1595_run0_eq (box27686_27_gram1595_run32_eq)

def box27686_27_gram1595 : Tree 12 := .close 42 0x409898b6967597539671867184719541762196b8867561759174978387a185a1854186217621984061a584938193a65376539143635284715371403143a79174978382735273807387a175a184a154a1a471a371
private theorem box27686_27_gram1595_checked : box27686_27_gram1595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1594_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1595_run (by decide +kernel)

private def box27686_27_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1594_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718671762196b88675617598a39783857387a1954186217621a94061a58193a65376539143635253414031984043a782735273a07375a184a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1596_run0 : Option (Grid 12) := box27686_27_gram1596_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1596_run0_eq : (box27686_27_gram1594_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718671762196b88675617598a39783857387a1954186217621a94061a58193a65376539143635253414031984043a782735273a07375a184a154a1a471a371)) = box27686_27_gram1596_run0 := by decide +kernel

private def box27686_27_gram1596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1596_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696756375))).map Grid.toRows)
private def box27686_27_gram1596_run32 : Option (Grid 12) := box27686_27_gram1596_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1596_run32_eq : (box27686_27_gram1596_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696756375)) = box27686_27_gram1596_run32 := by decide +kernel

private theorem box27686_27_gram1596_run : box27686_27_gram1594_right.bind (run row27686Orientation.signs 38 0x63b996b8b39898b69675637596718671762196b88675617598a39783857387a1954186217621a94061a58193a65376539143635253414031984043a782735273a07375a184a154a1a471a371) = box27686_27_gram1596_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b69675637596718671762196b88675617598a39783857387a1954186217621a94061a58193a65376539143635253414031984043a782735273a07375a184a154a1a471a371 box27686_27_gram1596_run0_eq (box27686_27_gram1596_run32_eq)

def box27686_27_gram1596 : Tree 12 := .close 38 0x63b996b8b39898b69675637596718671762196b88675617598a39783857387a1954186217621a94061a58193a65376539143635253414031984043a782735273a07375a184a154a1a471a371
private theorem box27686_27_gram1596_checked : box27686_27_gram1596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1594_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1596_run (by decide +kernel)

def box27686_27_gram1594 : Tree 12 := .split 11 0x81932173637232707653914363725371437170313270 1 10 (101651607059009) box27686_27_gram1595 box27686_27_gram1596
private theorem box27686_27_gram1594_checked : box27686_27_gram1594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1593_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1594_run box27686_27_gram1594_left_eq box27686_27_gram1594_right_eq box27686_27_gram1595_checked box27686_27_gram1596_checked

private def box27686_27_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1593_right.bind (run row27686Orientation.signs 10 0x2173637232707653637263715371437170313270))).map Grid.toRows)
private def box27686_27_gram1597_run0 : Option (Grid 12) := box27686_27_gram1597_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1597_run0_eq : (box27686_27_gram1593_right.bind (run row27686Orientation.signs 10 0x2173637232707653637263715371437170313270)) = box27686_27_gram1597_run0 := by decide +kernel

private theorem box27686_27_gram1597_run : box27686_27_gram1593_right.bind (run row27686Orientation.signs 10 0x2173637232707653637263715371437170313270) = box27686_27_gram1597_run0 :=
  box27686_27_gram1597_run0_eq

private def box27686_27_gram1597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1597_run0 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1597_left : Option (Grid 12) := box27686_27_gram1597_leftRows.map Grid.ofRows
private theorem box27686_27_gram1597_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1597_run0 0 0 1 10 (101651607059009) false = box27686_27_gram1597_left := by decide +kernel

private def box27686_27_gram1597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1597_run0 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1597_right : Option (Grid 12) := box27686_27_gram1597_rightRows.map Grid.ofRows
private theorem box27686_27_gram1597_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1597_run0 0 0 1 10 (101651607059009) true = box27686_27_gram1597_right := by decide +kernel

private def box27686_27_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1597_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b898b696756175975360729671867195417621984096b8617591749783867382738073635287a1762184a0a940984061a5849381935273a6537653914363525371403184a043a7a6755273a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1598_run0 : Option (Grid 12) := box27686_27_gram1598_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1598_run0_eq : (box27686_27_gram1597_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b898b696756175975360729671867195417621984096b8617591749783867382738073635287a1762184a0a940984061a5849381935273a6537653914363525371403184a043a7a6755273a073807387a175a154a1a471a371)) = box27686_27_gram1598_run0 := by decide +kernel

private def box27686_27_gram1598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1598_run0.bind (run row27686Orientation.signs 17 0x8621618086b960a996b898b696756175975360729671867195417621984096b86175))).map Grid.toRows)
private def box27686_27_gram1598_run32 : Option (Grid 12) := box27686_27_gram1598_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1598_run32_eq : (box27686_27_gram1598_run0.bind (run row27686Orientation.signs 17 0x8621618086b960a996b898b696756175975360729671867195417621984096b86175)) = box27686_27_gram1598_run32 := by decide +kernel

private theorem box27686_27_gram1598_run : box27686_27_gram1597_left.bind (run row27686Orientation.signs 49 0x8621618086b960a996b898b696756175975360729671867195417621984096b8617591749783867382738073635287a1762184a0a940984061a5849381935273a6537653914363525371403184a043a7a6755273a073807387a175a154a1a471a371) = box27686_27_gram1598_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x8621618086b960a996b898b696756175975360729671867195417621984096b8617591749783867382738073635287a1762184a0a940984061a5849381935273a6537653914363525371403184a043a7a6755273a073807387a175a154a1a471a371 box27686_27_gram1598_run0_eq (box27686_27_gram1598_run32_eq)

def box27686_27_gram1598 : Tree 12 := .close 49 0x8621618086b960a996b898b696756175975360729671867195417621984096b8617591749783867382738073635287a1762184a0a940984061a5849381935273a6537653914363525371403184a043a7a6755273a073807387a175a154a1a471a371
private theorem box27686_27_gram1598_checked : box27686_27_gram1598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1597_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1598_run (by decide +kernel)

private def box27686_27_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1597_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b88675617598a3978386738573975387a1954185417621a94061a584938193a6537653914363525341403143a7a9835273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1599_run0 : Option (Grid 12) := box27686_27_gram1599_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1599_run0_eq : (box27686_27_gram1597_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b88675617598a3978386738573975387a1954185417621a94061a584938193a6537653914363525341403143a7a9835273a07375a154a1a471a371)) = box27686_27_gram1599_run0 := by decide +kernel

private def box27686_27_gram1599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1599_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_27_gram1599_run32 : Option (Grid 12) := box27686_27_gram1599_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1599_run32_eq : (box27686_27_gram1599_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_27_gram1599_run32 := by decide +kernel

private theorem box27686_27_gram1599_run : box27686_27_gram1597_right.bind (run row27686Orientation.signs 36 0x86b996b898b696758671762196b88675617598a3978386738573975387a1954185417621a94061a584938193a6537653914363525341403143a7a9835273a07375a154a1a471a371) = box27686_27_gram1599_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696758671762196b88675617598a3978386738573975387a1954185417621a94061a584938193a6537653914363525341403143a7a9835273a07375a154a1a471a371 box27686_27_gram1599_run0_eq (box27686_27_gram1599_run32_eq)

def box27686_27_gram1599 : Tree 12 := .close 36 0x86b996b898b696758671762196b88675617598a3978386738573975387a1954185417621a94061a584938193a6537653914363525341403143a7a9835273a07375a154a1a471a371
private theorem box27686_27_gram1599_checked : box27686_27_gram1599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1597_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1599_run (by decide +kernel)

def box27686_27_gram1597 : Tree 12 := .split 10 0x2173637232707653637263715371437170313270 1 10 (101651607059009) box27686_27_gram1598 box27686_27_gram1599
private theorem box27686_27_gram1597_checked : box27686_27_gram1597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1593_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1597_run box27686_27_gram1597_left_eq box27686_27_gram1597_right_eq box27686_27_gram1598_checked box27686_27_gram1599_checked

def box27686_27_gram1593 : Tree 12 := .split 12 0x984084a0807387a1403184a743a7a07375a1a471a3717031 3 7 (85303353836932) box27686_27_gram1594 box27686_27_gram1597
private theorem box27686_27_gram1593_checked : box27686_27_gram1593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1592_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1593_run box27686_27_gram1593_left_eq box27686_27_gram1593_right_eq box27686_27_gram1594_checked box27686_27_gram1597_checked

private def box27686_27_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1592_right.bind (run row27686Orientation.signs 5 0x547175a1a47176517031))).map Grid.toRows)
private def box27686_27_gram1600_run0 : Option (Grid 12) := box27686_27_gram1600_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1600_run0_eq : (box27686_27_gram1592_right.bind (run row27686Orientation.signs 5 0x547175a1a47176517031)) = box27686_27_gram1600_run0 := by decide +kernel

private theorem box27686_27_gram1600_run : box27686_27_gram1592_right.bind (run row27686Orientation.signs 5 0x547175a1a47176517031) = box27686_27_gram1600_run0 :=
  box27686_27_gram1600_run0_eq

private def box27686_27_gram1600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1600_run0 0 0 3 7 (85303353836932) false).map Grid.toRows)
private def box27686_27_gram1600_left : Option (Grid 12) := box27686_27_gram1600_leftRows.map Grid.ofRows
private theorem box27686_27_gram1600_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1600_run0 0 0 3 7 (85303353836932) false = box27686_27_gram1600_left := by decide +kernel

private def box27686_27_gram1600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1600_run0 0 0 3 7 (85303353836932) true).map Grid.toRows)
private def box27686_27_gram1600_right : Option (Grid 12) := box27686_27_gram1600_rightRows.map Grid.ofRows
private theorem box27686_27_gram1600_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1600_run0 0 0 3 7 (85303353836932) true = box27686_27_gram1600_right := by decide +kernel

private def box27686_27_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1600_left.bind (run row27686Orientation.signs 32 0x61758173807387a1847176216175817387a176216175817387a176216175817387a176216175817387a176216175817387a19541762161a581732173a65376539143635287a140515031327043a787a35273a07350736372a072a371537170313270))).map Grid.toRows)
private def box27686_27_gram1601_run0 : Option (Grid 12) := box27686_27_gram1601_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1601_run0_eq : (box27686_27_gram1600_left.bind (run row27686Orientation.signs 32 0x61758173807387a1847176216175817387a176216175817387a176216175817387a176216175817387a176216175817387a19541762161a581732173a65376539143635287a140515031327043a787a35273a07350736372a072a371537170313270)) = box27686_27_gram1601_run0 := by decide +kernel

private def box27686_27_gram1601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1601_run0.bind (run row27686Orientation.signs 17 0x61758173807387a1847176216175817387a176216175817387a176216175817387a1))).map Grid.toRows)
private def box27686_27_gram1601_run32 : Option (Grid 12) := box27686_27_gram1601_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1601_run32_eq : (box27686_27_gram1601_run0.bind (run row27686Orientation.signs 17 0x61758173807387a1847176216175817387a176216175817387a176216175817387a1)) = box27686_27_gram1601_run32 := by decide +kernel

private theorem box27686_27_gram1601_run : box27686_27_gram1600_left.bind (run row27686Orientation.signs 49 0x61758173807387a1847176216175817387a176216175817387a176216175817387a176216175817387a176216175817387a19541762161a581732173a65376539143635287a140515031327043a787a35273a07350736372a072a371537170313270) = box27686_27_gram1601_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x61758173807387a1847176216175817387a176216175817387a176216175817387a176216175817387a176216175817387a19541762161a581732173a65376539143635287a140515031327043a787a35273a07350736372a072a371537170313270 box27686_27_gram1601_run0_eq (box27686_27_gram1601_run32_eq)

private def box27686_27_gram1601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1601_run32 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1601_left : Option (Grid 12) := box27686_27_gram1601_leftRows.map Grid.ofRows
private theorem box27686_27_gram1601_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1601_run32 0 0 1 10 (101651607059009) false = box27686_27_gram1601_left := by decide +kernel

private def box27686_27_gram1601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1601_run32 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1601_right : Option (Grid 12) := box27686_27_gram1601_rightRows.map Grid.ofRows
private theorem box27686_27_gram1601_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1601_run32 0 0 1 10 (101651607059009) true = box27686_27_gram1601_right := by decide +kernel

private def box27686_27_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1601_left.bind (run row27686Orientation.signs 23 0x70627681608186b996b898b6967186717621984096b86175978381738073975387a175a184a18671a47184a09830))).map Grid.toRows)
private def box27686_27_gram1602_run0 : Option (Grid 12) := box27686_27_gram1602_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1602_run0_eq : (box27686_27_gram1601_left.bind (run row27686Orientation.signs 23 0x70627681608186b996b898b6967186717621984096b86175978381738073975387a175a184a18671a47184a09830)) = box27686_27_gram1602_run0 := by decide +kernel

private theorem box27686_27_gram1602_run : box27686_27_gram1601_left.bind (run row27686Orientation.signs 23 0x70627681608186b996b898b6967186717621984096b86175978381738073975387a175a184a18671a47184a09830) = box27686_27_gram1602_run0 :=
  box27686_27_gram1602_run0_eq

def box27686_27_gram1602 : Tree 12 := .close 23 0x70627681608186b996b898b6967186717621984096b86175978381738073975387a175a184a18671a47184a09830
private theorem box27686_27_gram1602_checked : box27686_27_gram1602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1601_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1602_run (by decide +kernel)

private def box27686_27_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1601_right.bind (run row27686Orientation.signs 29 0x826186b996b898b696756175978382738173975387a18671537195417621984096b861758173807387a175a184a154a18671a471762184a09830))).map Grid.toRows)
private def box27686_27_gram1603_run0 : Option (Grid 12) := box27686_27_gram1603_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1603_run0_eq : (box27686_27_gram1601_right.bind (run row27686Orientation.signs 29 0x826186b996b898b696756175978382738173975387a18671537195417621984096b861758173807387a175a184a154a18671a471762184a09830)) = box27686_27_gram1603_run0 := by decide +kernel

private theorem box27686_27_gram1603_run : box27686_27_gram1601_right.bind (run row27686Orientation.signs 29 0x826186b996b898b696756175978382738173975387a18671537195417621984096b861758173807387a175a184a154a18671a471762184a09830) = box27686_27_gram1603_run0 :=
  box27686_27_gram1603_run0_eq

def box27686_27_gram1603 : Tree 12 := .close 29 0x826186b996b898b696756175978382738173975387a18671537195417621984096b861758173807387a175a184a154a18671a471762184a09830
private theorem box27686_27_gram1603_checked : box27686_27_gram1603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1601_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1603_run (by decide +kernel)

def box27686_27_gram1601 : Tree 12 := .split 49 0x61758173807387a1847176216175817387a176216175817387a176216175817387a176216175817387a176216175817387a19541762161a581732173a65376539143635287a140515031327043a787a35273a07350736372a072a371537170313270 1 10 (101651607059009) box27686_27_gram1602 box27686_27_gram1603
private theorem box27686_27_gram1601_checked : box27686_27_gram1601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1600_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1601_run box27686_27_gram1601_left_eq box27686_27_gram1601_right_eq box27686_27_gram1602_checked box27686_27_gram1603_checked

private def box27686_27_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1600_right.bind (run row27686Orientation.signs 20 0x817387a18173635287a1527381732173637287a18471405150313270507376536372537170313270))).map Grid.toRows)
private def box27686_27_gram1604_run0 : Option (Grid 12) := box27686_27_gram1604_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1604_run0_eq : (box27686_27_gram1600_right.bind (run row27686Orientation.signs 20 0x817387a18173635287a1527381732173637287a18471405150313270507376536372537170313270)) = box27686_27_gram1604_run0 := by decide +kernel

private theorem box27686_27_gram1604_run : box27686_27_gram1600_right.bind (run row27686Orientation.signs 20 0x817387a18173635287a1527381732173637287a18471405150313270507376536372537170313270) = box27686_27_gram1604_run0 :=
  box27686_27_gram1604_run0_eq

private def box27686_27_gram1604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1604_run0 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1604_left : Option (Grid 12) := box27686_27_gram1604_leftRows.map Grid.ofRows
private theorem box27686_27_gram1604_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1604_run0 0 0 1 10 (101651607059009) false = box27686_27_gram1604_left := by decide +kernel

private def box27686_27_gram1604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1604_run0 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1604_right : Option (Grid 12) := box27686_27_gram1604_rightRows.map Grid.ofRows
private theorem box27686_27_gram1604_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1604_run0 0 0 1 10 (101651607059009) true = box27686_27_gram1604_right := by decide +kernel

private def box27686_27_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1604_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186717621984096b861759783827381738073975387a184a1867140519541503176219840617581735073914387a184a153714051762184a043a761a58173a0738073a653765387a175a154a1a371))).map Grid.toRows)
private def box27686_27_gram1605_run0 : Option (Grid 12) := box27686_27_gram1605_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1605_run0_eq : (box27686_27_gram1604_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186717621984096b861759783827381738073975387a184a1867140519541503176219840617581735073914387a184a153714051762184a043a761a58173a0738073a653765387a175a154a1a371)) = box27686_27_gram1605_run0 := by decide +kernel

private def box27686_27_gram1605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1605_run0.bind (run row27686Orientation.signs 13 0x826186b996b898b66175967186717621984096b8617597838273))).map Grid.toRows)
private def box27686_27_gram1605_run32 : Option (Grid 12) := box27686_27_gram1605_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1605_run32_eq : (box27686_27_gram1605_run0.bind (run row27686Orientation.signs 13 0x826186b996b898b66175967186717621984096b8617597838273)) = box27686_27_gram1605_run32 := by decide +kernel

private theorem box27686_27_gram1605_run : box27686_27_gram1604_left.bind (run row27686Orientation.signs 45 0x826186b996b898b66175967186717621984096b861759783827381738073975387a184a1867140519541503176219840617581735073914387a184a153714051762184a043a761a58173a0738073a653765387a175a154a1a371) = box27686_27_gram1605_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x826186b996b898b66175967186717621984096b861759783827381738073975387a184a1867140519541503176219840617581735073914387a184a153714051762184a043a761a58173a0738073a653765387a175a154a1a371 box27686_27_gram1605_run0_eq (box27686_27_gram1605_run32_eq)

def box27686_27_gram1605 : Tree 12 := .close 45 0x826186b996b898b66175967186717621984096b861759783827381738073975387a184a1867140519541503176219840617581735073914387a184a153714051762184a043a761a58173a0738073a653765387a175a154a1a371
private theorem box27686_27_gram1605_checked : box27686_27_gram1605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1604_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1605_run (by decide +kernel)

private def box27686_27_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1604_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b86175978381738073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a043a761a58173a0738073a653765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1606_run0 : Option (Grid 12) := box27686_27_gram1606_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1606_run0_eq : (box27686_27_gram1604_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b86175978381738073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a043a761a58173a0738073a653765387a175a154a1a471a371)) = box27686_27_gram1606_run0 := by decide +kernel

private def box27686_27_gram1606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1606_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186717621984096b8617597838173))).map Grid.toRows)
private def box27686_27_gram1606_run32 : Option (Grid 12) := box27686_27_gram1606_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1606_run32_eq : (box27686_27_gram1606_run0.bind (run row27686Orientation.signs 11 0x86b996b898b6967186717621984096b8617597838173)) = box27686_27_gram1606_run32 := by decide +kernel

private theorem box27686_27_gram1606_run : box27686_27_gram1604_right.bind (run row27686Orientation.signs 43 0x86b996b898b6967186717621984096b86175978381738073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a043a761a58173a0738073a653765387a175a154a1a471a371) = box27686_27_gram1606_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b6967186717621984096b86175978381738073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a043a761a58173a0738073a653765387a175a154a1a471a371 box27686_27_gram1606_run0_eq (box27686_27_gram1606_run32_eq)

def box27686_27_gram1606 : Tree 12 := .close 43 0x86b996b898b6967186717621984096b86175978381738073975387a184a1867140519541503176219840617581738073914387a184a153714051762184a043a761a58173a0738073a653765387a175a154a1a471a371
private theorem box27686_27_gram1606_checked : box27686_27_gram1606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1604_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1606_run (by decide +kernel)

def box27686_27_gram1604 : Tree 12 := .split 20 0x817387a18173635287a1527381732173637287a18471405150313270507376536372537170313270 1 10 (101651607059009) box27686_27_gram1605 box27686_27_gram1606
private theorem box27686_27_gram1604_checked : box27686_27_gram1604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1600_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1604_run box27686_27_gram1604_left_eq box27686_27_gram1604_right_eq box27686_27_gram1605_checked box27686_27_gram1606_checked

def box27686_27_gram1600 : Tree 12 := .split 5 0x547175a1a47176517031 3 7 (85303353836932) box27686_27_gram1601 box27686_27_gram1604
private theorem box27686_27_gram1600_checked : box27686_27_gram1600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1592_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1600_run box27686_27_gram1600_left_eq box27686_27_gram1600_right_eq box27686_27_gram1601_checked box27686_27_gram1604_checked

def box27686_27_gram1592 : Tree 12 := .split 2 0x87a3a371 1 7 (-39416545444152) box27686_27_gram1593 box27686_27_gram1600
theorem box27686_27_gram1592_checked : box27686_27_gram1592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1591_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1592_run box27686_27_gram1592_left_eq box27686_27_gram1592_right_eq box27686_27_gram1593_checked box27686_27_gram1600_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
