module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram456_right.bind (run row12112Orientation.signs 10 0x3210728361302130321042536582603282312130))).map Grid.toRows)
private def box12112_17_gram614_run0 : Option (Grid 12) := box12112_17_gram614_run0Rows.map Grid.ofRows
private theorem box12112_17_gram614_run0_eq : (box12112_17_gram456_right.bind (run row12112Orientation.signs 10 0x3210728361302130321042536582603282312130)) = box12112_17_gram614_run0 := by decide +kernel

private theorem box12112_17_gram614_run : box12112_17_gram456_right.bind (run row12112Orientation.signs 10 0x3210728361302130321042536582603282312130) = box12112_17_gram614_run0 :=
  box12112_17_gram614_run0_eq

private def box12112_17_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram614_run0 0 0 3 6 (64034474783213) false).map Grid.toRows)
private def box12112_17_gram614_left : Option (Grid 12) := box12112_17_gram614_leftRows.map Grid.ofRows
private theorem box12112_17_gram614_left_eq : splitChild? row12112Orientation.signs box12112_17_gram614_run0 0 0 3 6 (64034474783213) false = box12112_17_gram614_left := by decide +kernel

private def box12112_17_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram614_run0 0 0 3 6 (64034474783213) true).map Grid.toRows)
private def box12112_17_gram614_right : Option (Grid 12) := box12112_17_gram614_rightRows.map Grid.ofRows
private theorem box12112_17_gram614_right_eq : splitChild? row12112Orientation.signs box12112_17_gram614_run0 0 0 3 6 (64034474783213) true = box12112_17_gram614_right := by decide +kernel

private theorem box12112_17_gram615_run : box12112_17_gram614_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram614_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram614_left

private def box12112_17_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram614_left 0 0 3 6 (40188086196931) false).map Grid.toRows)
private def box12112_17_gram615_left : Option (Grid 12) := box12112_17_gram615_leftRows.map Grid.ofRows
private theorem box12112_17_gram615_left_eq : splitChild? row12112Orientation.signs box12112_17_gram614_left 0 0 3 6 (40188086196931) false = box12112_17_gram615_left := by decide +kernel

private def box12112_17_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram614_left 0 0 3 6 (40188086196931) true).map Grid.toRows)
private def box12112_17_gram615_right : Option (Grid 12) := box12112_17_gram615_rightRows.map Grid.ofRows
private theorem box12112_17_gram615_right_eq : splitChild? row12112Orientation.signs box12112_17_gram614_left 0 0 3 6 (40188086196931) true = box12112_17_gram615_right := by decide +kernel

private def box12112_17_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram615_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_17_gram616_run0 : Option (Grid 12) := box12112_17_gram616_run0Rows.map Grid.ofRows
private theorem box12112_17_gram616_run0_eq : (box12112_17_gram615_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_17_gram616_run0 := by decide +kernel

private theorem box12112_17_gram616_run : box12112_17_gram615_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_17_gram616_run0 :=
  box12112_17_gram616_run0_eq

private def box12112_17_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram616_run0 0 0 2 8 (-133545209892516) false).map Grid.toRows)
private def box12112_17_gram616_left : Option (Grid 12) := box12112_17_gram616_leftRows.map Grid.ofRows
private theorem box12112_17_gram616_left_eq : splitChild? row12112Orientation.signs box12112_17_gram616_run0 0 0 2 8 (-133545209892516) false = box12112_17_gram616_left := by decide +kernel

private def box12112_17_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram616_run0 0 0 2 8 (-133545209892516) true).map Grid.toRows)
private def box12112_17_gram616_right : Option (Grid 12) := box12112_17_gram616_rightRows.map Grid.ofRows
private theorem box12112_17_gram616_right_eq : splitChild? row12112Orientation.signs box12112_17_gram616_run0 0 0 2 8 (-133545209892516) true = box12112_17_gram616_right := by decide +kernel

private def box12112_17_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram616_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram617_run0 : Option (Grid 12) := box12112_17_gram617_run0Rows.map Grid.ofRows
private theorem box12112_17_gram617_run0_eq : (box12112_17_gram616_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram617_run0 := by decide +kernel

private theorem box12112_17_gram617_run : box12112_17_gram616_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram617_run0 :=
  box12112_17_gram617_run0_eq

def box12112_17_gram617 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram617_checked : box12112_17_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram616_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram617_run (by decide +kernel)

private def box12112_17_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram616_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_17_gram618_run0 : Option (Grid 12) := box12112_17_gram618_run0Rows.map Grid.ofRows
private theorem box12112_17_gram618_run0_eq : (box12112_17_gram616_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_17_gram618_run0 := by decide +kernel

private theorem box12112_17_gram618_run : box12112_17_gram616_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_17_gram618_run0 :=
  box12112_17_gram618_run0_eq

private def box12112_17_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram618_run0 0 0 2 3 (90802524470974) false).map Grid.toRows)
private def box12112_17_gram618_left : Option (Grid 12) := box12112_17_gram618_leftRows.map Grid.ofRows
private theorem box12112_17_gram618_left_eq : splitChild? row12112Orientation.signs box12112_17_gram618_run0 0 0 2 3 (90802524470974) false = box12112_17_gram618_left := by decide +kernel

private def box12112_17_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram618_run0 0 0 2 3 (90802524470974) true).map Grid.toRows)
private def box12112_17_gram618_right : Option (Grid 12) := box12112_17_gram618_rightRows.map Grid.ofRows
private theorem box12112_17_gram618_right_eq : splitChild? row12112Orientation.signs box12112_17_gram618_run0 0 0 2 3 (90802524470974) true = box12112_17_gram618_right := by decide +kernel

private def box12112_17_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram618_left.bind (run row12112Orientation.signs 15 0x619464304031432143919382927142107283918393628132613292712130))).map Grid.toRows)
private def box12112_17_gram619_run0 : Option (Grid 12) := box12112_17_gram619_run0Rows.map Grid.ofRows
private theorem box12112_17_gram619_run0_eq : (box12112_17_gram618_left.bind (run row12112Orientation.signs 15 0x619464304031432143919382927142107283918393628132613292712130)) = box12112_17_gram619_run0 := by decide +kernel

private theorem box12112_17_gram619_run : box12112_17_gram618_left.bind (run row12112Orientation.signs 15 0x619464304031432143919382927142107283918393628132613292712130) = box12112_17_gram619_run0 :=
  box12112_17_gram619_run0_eq

def box12112_17_gram619 : Tree 12 := .close 15 0x619464304031432143919382927142107283918393628132613292712130
private theorem box12112_17_gram619_checked : box12112_17_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram618_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram619_run (by decide +kernel)

private def box12112_17_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram618_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram620_run0 : Option (Grid 12) := box12112_17_gram620_run0Rows.map Grid.ofRows
private theorem box12112_17_gram620_run0_eq : (box12112_17_gram618_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram620_run0 := by decide +kernel

private theorem box12112_17_gram620_run : box12112_17_gram618_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram620_run0 :=
  box12112_17_gram620_run0_eq

def box12112_17_gram620 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram620_checked : box12112_17_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram618_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram620_run (by decide +kernel)

def box12112_17_gram618 : Tree 12 := .split 1 0x7285 2 3 (90802524470974) box12112_17_gram619 box12112_17_gram620
private theorem box12112_17_gram618_checked : box12112_17_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram616_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram618_run box12112_17_gram618_left_eq box12112_17_gram618_right_eq box12112_17_gram619_checked box12112_17_gram620_checked

def box12112_17_gram616 : Tree 12 := .split 6 0x752151325120506365326032 2 8 (-133545209892516) box12112_17_gram617 box12112_17_gram618
private theorem box12112_17_gram616_checked : box12112_17_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram615_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram616_run box12112_17_gram616_left_eq box12112_17_gram616_right_eq box12112_17_gram617_checked box12112_17_gram618_checked

private theorem box12112_17_gram621_run : box12112_17_gram615_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram615_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram615_right

private def box12112_17_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram615_right 0 0 2 8 (-133545209892516) false).map Grid.toRows)
private def box12112_17_gram621_left : Option (Grid 12) := box12112_17_gram621_leftRows.map Grid.ofRows
private theorem box12112_17_gram621_left_eq : splitChild? row12112Orientation.signs box12112_17_gram615_right 0 0 2 8 (-133545209892516) false = box12112_17_gram621_left := by decide +kernel

private def box12112_17_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram615_right 0 0 2 8 (-133545209892516) true).map Grid.toRows)
private def box12112_17_gram621_right : Option (Grid 12) := box12112_17_gram621_rightRows.map Grid.ofRows
private theorem box12112_17_gram621_right_eq : splitChild? row12112Orientation.signs box12112_17_gram615_right 0 0 2 8 (-133545209892516) true = box12112_17_gram621_right := by decide +kernel

private def box12112_17_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram621_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram622_run0 : Option (Grid 12) := box12112_17_gram622_run0Rows.map Grid.ofRows
private theorem box12112_17_gram622_run0_eq : (box12112_17_gram621_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram622_run0 := by decide +kernel

private theorem box12112_17_gram622_run : box12112_17_gram621_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram622_run0 :=
  box12112_17_gram622_run0_eq

def box12112_17_gram622 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram622_checked : box12112_17_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram621_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram622_run (by decide +kernel)

private theorem box12112_17_gram623_run : box12112_17_gram621_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram621_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram621_right

private def box12112_17_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram621_right 0 0 2 3 (90802524470974) false).map Grid.toRows)
private def box12112_17_gram623_left : Option (Grid 12) := box12112_17_gram623_leftRows.map Grid.ofRows
private theorem box12112_17_gram623_left_eq : splitChild? row12112Orientation.signs box12112_17_gram621_right 0 0 2 3 (90802524470974) false = box12112_17_gram623_left := by decide +kernel

private def box12112_17_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram621_right 0 0 2 3 (90802524470974) true).map Grid.toRows)
private def box12112_17_gram623_right : Option (Grid 12) := box12112_17_gram623_rightRows.map Grid.ofRows
private theorem box12112_17_gram623_right_eq : splitChild? row12112Orientation.signs box12112_17_gram621_right 0 0 2 3 (90802524470974) true = box12112_17_gram623_right := by decide +kernel

private def box12112_17_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram623_left.bind (run row12112Orientation.signs 8 0x42104031439191839362927181322130))).map Grid.toRows)
private def box12112_17_gram624_run0 : Option (Grid 12) := box12112_17_gram624_run0Rows.map Grid.ofRows
private theorem box12112_17_gram624_run0_eq : (box12112_17_gram623_left.bind (run row12112Orientation.signs 8 0x42104031439191839362927181322130)) = box12112_17_gram624_run0 := by decide +kernel

private theorem box12112_17_gram624_run : box12112_17_gram623_left.bind (run row12112Orientation.signs 8 0x42104031439191839362927181322130) = box12112_17_gram624_run0 :=
  box12112_17_gram624_run0_eq

private def box12112_17_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram624_run0 0 0 3 6 (52111280490072) false).map Grid.toRows)
private def box12112_17_gram624_left : Option (Grid 12) := box12112_17_gram624_leftRows.map Grid.ofRows
private theorem box12112_17_gram624_left_eq : splitChild? row12112Orientation.signs box12112_17_gram624_run0 0 0 3 6 (52111280490072) false = box12112_17_gram624_left := by decide +kernel

private def box12112_17_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram624_run0 0 0 3 6 (52111280490072) true).map Grid.toRows)
private def box12112_17_gram624_right : Option (Grid 12) := box12112_17_gram624_rightRows.map Grid.ofRows
private theorem box12112_17_gram624_right_eq : splitChild? row12112Orientation.signs box12112_17_gram624_run0 0 0 3 6 (52111280490072) true = box12112_17_gram624_right := by decide +kernel

private def box12112_17_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram624_left.bind (run row12112Orientation.signs 9 0x619464304063432143919183936261326032))).map Grid.toRows)
private def box12112_17_gram625_run0 : Option (Grid 12) := box12112_17_gram625_run0Rows.map Grid.ofRows
private theorem box12112_17_gram625_run0_eq : (box12112_17_gram624_left.bind (run row12112Orientation.signs 9 0x619464304063432143919183936261326032)) = box12112_17_gram625_run0 := by decide +kernel

private theorem box12112_17_gram625_run : box12112_17_gram624_left.bind (run row12112Orientation.signs 9 0x619464304063432143919183936261326032) = box12112_17_gram625_run0 :=
  box12112_17_gram625_run0_eq

def box12112_17_gram625 : Tree 12 := .close 9 0x619464304063432143919183936261326032
private theorem box12112_17_gram625_checked : box12112_17_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram624_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram625_run (by decide +kernel)

private def box12112_17_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram624_right.bind (run row12112Orientation.signs 10 0x6031632161946430403143214391936261326032))).map Grid.toRows)
private def box12112_17_gram626_run0 : Option (Grid 12) := box12112_17_gram626_run0Rows.map Grid.ofRows
private theorem box12112_17_gram626_run0_eq : (box12112_17_gram624_right.bind (run row12112Orientation.signs 10 0x6031632161946430403143214391936261326032)) = box12112_17_gram626_run0 := by decide +kernel

private theorem box12112_17_gram626_run : box12112_17_gram624_right.bind (run row12112Orientation.signs 10 0x6031632161946430403143214391936261326032) = box12112_17_gram626_run0 :=
  box12112_17_gram626_run0_eq

def box12112_17_gram626 : Tree 12 := .close 10 0x6031632161946430403143214391936261326032
private theorem box12112_17_gram626_checked : box12112_17_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram624_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram626_run (by decide +kernel)

def box12112_17_gram624 : Tree 12 := .split 8 0x42104031439191839362927181322130 3 6 (52111280490072) box12112_17_gram625 box12112_17_gram626
private theorem box12112_17_gram624_checked : box12112_17_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram623_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram624_run box12112_17_gram624_left_eq box12112_17_gram624_right_eq box12112_17_gram625_checked box12112_17_gram626_checked

private def box12112_17_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram623_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram627_run0 : Option (Grid 12) := box12112_17_gram627_run0Rows.map Grid.ofRows
private theorem box12112_17_gram627_run0_eq : (box12112_17_gram623_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram627_run0 := by decide +kernel

private theorem box12112_17_gram627_run : box12112_17_gram623_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram627_run0 :=
  box12112_17_gram627_run0_eq

def box12112_17_gram627 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram627_checked : box12112_17_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram623_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram627_run (by decide +kernel)

def box12112_17_gram623 : Tree 12 := .split 0 0x0 2 3 (90802524470974) box12112_17_gram624 box12112_17_gram627
private theorem box12112_17_gram623_checked : box12112_17_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram621_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram623_run box12112_17_gram623_left_eq box12112_17_gram623_right_eq box12112_17_gram624_checked box12112_17_gram627_checked

def box12112_17_gram621 : Tree 12 := .split 0 0x0 2 8 (-133545209892516) box12112_17_gram622 box12112_17_gram623
private theorem box12112_17_gram621_checked : box12112_17_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram615_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram621_run box12112_17_gram621_left_eq box12112_17_gram621_right_eq box12112_17_gram622_checked box12112_17_gram623_checked

def box12112_17_gram615 : Tree 12 := .split 0 0x0 3 6 (40188086196931) box12112_17_gram616 box12112_17_gram621
private theorem box12112_17_gram615_checked : box12112_17_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram614_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram615_run box12112_17_gram615_left_eq box12112_17_gram615_right_eq box12112_17_gram616_checked box12112_17_gram621_checked

private theorem box12112_17_gram628_run : box12112_17_gram614_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram614_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram614_right

private def box12112_17_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram614_right 0 0 3 6 (87880863369495) false).map Grid.toRows)
private def box12112_17_gram628_left : Option (Grid 12) := box12112_17_gram628_leftRows.map Grid.ofRows
private theorem box12112_17_gram628_left_eq : splitChild? row12112Orientation.signs box12112_17_gram614_right 0 0 3 6 (87880863369495) false = box12112_17_gram628_left := by decide +kernel

private def box12112_17_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram614_right 0 0 3 6 (87880863369495) true).map Grid.toRows)
private def box12112_17_gram628_right : Option (Grid 12) := box12112_17_gram628_rightRows.map Grid.ofRows
private theorem box12112_17_gram628_right_eq : splitChild? row12112Orientation.signs box12112_17_gram614_right 0 0 3 6 (87880863369495) true = box12112_17_gram628_right := by decide +kernel

private def box12112_17_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram628_left.bind (run row12112Orientation.signs 7 0x752151325120b263506365326032))).map Grid.toRows)
private def box12112_17_gram629_run0 : Option (Grid 12) := box12112_17_gram629_run0Rows.map Grid.ofRows
private theorem box12112_17_gram629_run0_eq : (box12112_17_gram628_left.bind (run row12112Orientation.signs 7 0x752151325120b263506365326032)) = box12112_17_gram629_run0 := by decide +kernel

private theorem box12112_17_gram629_run : box12112_17_gram628_left.bind (run row12112Orientation.signs 7 0x752151325120b263506365326032) = box12112_17_gram629_run0 :=
  box12112_17_gram629_run0_eq

private def box12112_17_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram629_run0 0 0 2 8 (-133545209892516) false).map Grid.toRows)
private def box12112_17_gram629_left : Option (Grid 12) := box12112_17_gram629_leftRows.map Grid.ofRows
private theorem box12112_17_gram629_left_eq : splitChild? row12112Orientation.signs box12112_17_gram629_run0 0 0 2 8 (-133545209892516) false = box12112_17_gram629_left := by decide +kernel

private def box12112_17_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram629_run0 0 0 2 8 (-133545209892516) true).map Grid.toRows)
private def box12112_17_gram629_right : Option (Grid 12) := box12112_17_gram629_rightRows.map Grid.ofRows
private theorem box12112_17_gram629_right_eq : splitChild? row12112Orientation.signs box12112_17_gram629_run0 0 0 2 8 (-133545209892516) true = box12112_17_gram629_right := by decide +kernel

private def box12112_17_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram629_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram630_run0 : Option (Grid 12) := box12112_17_gram630_run0Rows.map Grid.ofRows
private theorem box12112_17_gram630_run0_eq : (box12112_17_gram629_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram630_run0 := by decide +kernel

private theorem box12112_17_gram630_run : box12112_17_gram629_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram630_run0 :=
  box12112_17_gram630_run0_eq

def box12112_17_gram630 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram630_checked : box12112_17_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram629_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram630_run (by decide +kernel)

private def box12112_17_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram629_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_17_gram631_run0 : Option (Grid 12) := box12112_17_gram631_run0Rows.map Grid.ofRows
private theorem box12112_17_gram631_run0_eq : (box12112_17_gram629_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_17_gram631_run0 := by decide +kernel

private theorem box12112_17_gram631_run : box12112_17_gram629_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_17_gram631_run0 :=
  box12112_17_gram631_run0_eq

private def box12112_17_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram631_run0 0 0 2 3 (90802524470974) false).map Grid.toRows)
private def box12112_17_gram631_left : Option (Grid 12) := box12112_17_gram631_leftRows.map Grid.ofRows
private theorem box12112_17_gram631_left_eq : splitChild? row12112Orientation.signs box12112_17_gram631_run0 0 0 2 3 (90802524470974) false = box12112_17_gram631_left := by decide +kernel

private def box12112_17_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram631_run0 0 0 2 3 (90802524470974) true).map Grid.toRows)
private def box12112_17_gram631_right : Option (Grid 12) := box12112_17_gram631_rightRows.map Grid.ofRows
private theorem box12112_17_gram631_right_eq : splitChild? row12112Orientation.signs box12112_17_gram631_run0 0 0 2 3 (90802524470974) true = box12112_17_gram631_right := by decide +kernel

private def box12112_17_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram631_left.bind (run row12112Orientation.signs 32 0xb241b421b2634263b372b172b4326432432142304296b263b3724031432164304210b263b37240314321b263b372439142107283b2639362b16291626132603292712130))).map Grid.toRows)
private def box12112_17_gram632_run0 : Option (Grid 12) := box12112_17_gram632_run0Rows.map Grid.ofRows
private theorem box12112_17_gram632_run0_eq : (box12112_17_gram631_left.bind (run row12112Orientation.signs 32 0xb241b421b2634263b372b172b4326432432142304296b263b3724031432164304210b263b37240314321b263b372439142107283b2639362b16291626132603292712130)) = box12112_17_gram632_run0 := by decide +kernel

private def box12112_17_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram632_run0.bind (run row12112Orientation.signs 2 0xb241b421))).map Grid.toRows)
private def box12112_17_gram632_run32 : Option (Grid 12) := box12112_17_gram632_run32Rows.map Grid.ofRows
private theorem box12112_17_gram632_run32_eq : (box12112_17_gram632_run0.bind (run row12112Orientation.signs 2 0xb241b421)) = box12112_17_gram632_run32 := by decide +kernel

private theorem box12112_17_gram632_run : box12112_17_gram631_left.bind (run row12112Orientation.signs 34 0xb241b421b2634263b372b172b4326432432142304296b263b3724031432164304210b263b37240314321b263b372439142107283b2639362b16291626132603292712130) = box12112_17_gram632_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb241b421b2634263b372b172b4326432432142304296b263b3724031432164304210b263b37240314321b263b372439142107283b2639362b16291626132603292712130 box12112_17_gram632_run0_eq (box12112_17_gram632_run32_eq)

def box12112_17_gram632 : Tree 12 := .close 34 0xb241b421b2634263b372b172b4326432432142304296b263b3724031432164304210b263b37240314321b263b372439142107283b2639362b16291626132603292712130
private theorem box12112_17_gram632_checked : box12112_17_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram631_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram632_run (by decide +kernel)

private def box12112_17_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram631_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram633_run0 : Option (Grid 12) := box12112_17_gram633_run0Rows.map Grid.ofRows
private theorem box12112_17_gram633_run0_eq : (box12112_17_gram631_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram633_run0 := by decide +kernel

private theorem box12112_17_gram633_run : box12112_17_gram631_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram633_run0 :=
  box12112_17_gram633_run0_eq

def box12112_17_gram633 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram633_checked : box12112_17_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram631_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram633_run (by decide +kernel)

def box12112_17_gram631 : Tree 12 := .split 1 0x7285 2 3 (90802524470974) box12112_17_gram632 box12112_17_gram633
private theorem box12112_17_gram631_checked : box12112_17_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram629_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram631_run box12112_17_gram631_left_eq box12112_17_gram631_right_eq box12112_17_gram632_checked box12112_17_gram633_checked

def box12112_17_gram629 : Tree 12 := .split 7 0x752151325120b263506365326032 2 8 (-133545209892516) box12112_17_gram630 box12112_17_gram631
private theorem box12112_17_gram629_checked : box12112_17_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram628_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram629_run box12112_17_gram629_left_eq box12112_17_gram629_right_eq box12112_17_gram630_checked box12112_17_gram631_checked

private def box12112_17_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram628_right.bind (run row12112Orientation.signs 10 0x752172857521b12051325120b063506365326032))).map Grid.toRows)
private def box12112_17_gram634_run0 : Option (Grid 12) := box12112_17_gram634_run0Rows.map Grid.ofRows
private theorem box12112_17_gram634_run0_eq : (box12112_17_gram628_right.bind (run row12112Orientation.signs 10 0x752172857521b12051325120b063506365326032)) = box12112_17_gram634_run0 := by decide +kernel

private theorem box12112_17_gram634_run : box12112_17_gram628_right.bind (run row12112Orientation.signs 10 0x752172857521b12051325120b063506365326032) = box12112_17_gram634_run0 :=
  box12112_17_gram634_run0_eq

private def box12112_17_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram634_run0 0 0 2 8 (-133545209892516) false).map Grid.toRows)
private def box12112_17_gram634_left : Option (Grid 12) := box12112_17_gram634_leftRows.map Grid.ofRows
private theorem box12112_17_gram634_left_eq : splitChild? row12112Orientation.signs box12112_17_gram634_run0 0 0 2 8 (-133545209892516) false = box12112_17_gram634_left := by decide +kernel

private def box12112_17_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram634_run0 0 0 2 8 (-133545209892516) true).map Grid.toRows)
private def box12112_17_gram634_right : Option (Grid 12) := box12112_17_gram634_rightRows.map Grid.ofRows
private theorem box12112_17_gram634_right_eq : splitChild? row12112Orientation.signs box12112_17_gram634_run0 0 0 2 8 (-133545209892516) true = box12112_17_gram634_right := by decide +kernel

private def box12112_17_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram634_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram635_run0 : Option (Grid 12) := box12112_17_gram635_run0Rows.map Grid.ofRows
private theorem box12112_17_gram635_run0_eq : (box12112_17_gram634_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram635_run0 := by decide +kernel

private theorem box12112_17_gram635_run : box12112_17_gram634_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram635_run0 :=
  box12112_17_gram635_run0_eq

def box12112_17_gram635 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram635_checked : box12112_17_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram634_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram635_run (by decide +kernel)

private def box12112_17_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram634_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_17_gram636_run0 : Option (Grid 12) := box12112_17_gram636_run0Rows.map Grid.ofRows
private theorem box12112_17_gram636_run0_eq : (box12112_17_gram634_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_17_gram636_run0 := by decide +kernel

private theorem box12112_17_gram636_run : box12112_17_gram634_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_17_gram636_run0 :=
  box12112_17_gram636_run0_eq

private def box12112_17_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram636_run0 0 0 2 3 (90802524470974) false).map Grid.toRows)
private def box12112_17_gram636_left : Option (Grid 12) := box12112_17_gram636_leftRows.map Grid.ofRows
private theorem box12112_17_gram636_left_eq : splitChild? row12112Orientation.signs box12112_17_gram636_run0 0 0 2 3 (90802524470974) false = box12112_17_gram636_left := by decide +kernel

private def box12112_17_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram636_run0 0 0 2 3 (90802524470974) true).map Grid.toRows)
private def box12112_17_gram636_right : Option (Grid 12) := box12112_17_gram636_rightRows.map Grid.ofRows
private theorem box12112_17_gram636_right_eq : splitChild? row12112Orientation.signs box12112_17_gram636_run0 0 0 2 3 (90802524470974) true = box12112_17_gram636_right := by decide +kernel

private def box12112_17_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram636_left.bind (run row12112Orientation.signs 32 0xb241b4214296b1a4b172b4326451423054ba4296b563b263b372b362b43240314321643042304210b263b37240314321b263b37243914210a1947283b26393629162653261325132603292712130))).map Grid.toRows)
private def box12112_17_gram637_run0 : Option (Grid 12) := box12112_17_gram637_run0Rows.map Grid.ofRows
private theorem box12112_17_gram637_run0_eq : (box12112_17_gram636_left.bind (run row12112Orientation.signs 32 0xb241b4214296b1a4b172b4326451423054ba4296b563b263b372b362b43240314321643042304210b263b37240314321b263b37243914210a1947283b26393629162653261325132603292712130)) = box12112_17_gram637_run0 := by decide +kernel

private def box12112_17_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram637_run0.bind (run row12112Orientation.signs 7 0xb241b4214296b1a4b172b4326451))).map Grid.toRows)
private def box12112_17_gram637_run32 : Option (Grid 12) := box12112_17_gram637_run32Rows.map Grid.ofRows
private theorem box12112_17_gram637_run32_eq : (box12112_17_gram637_run0.bind (run row12112Orientation.signs 7 0xb241b4214296b1a4b172b4326451)) = box12112_17_gram637_run32 := by decide +kernel

private theorem box12112_17_gram637_run : box12112_17_gram636_left.bind (run row12112Orientation.signs 39 0xb241b4214296b1a4b172b4326451423054ba4296b563b263b372b362b43240314321643042304210b263b37240314321b263b37243914210a1947283b26393629162653261325132603292712130) = box12112_17_gram637_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb241b4214296b1a4b172b4326451423054ba4296b563b263b372b362b43240314321643042304210b263b37240314321b263b37243914210a1947283b26393629162653261325132603292712130 box12112_17_gram637_run0_eq (box12112_17_gram637_run32_eq)

def box12112_17_gram637 : Tree 12 := .close 39 0xb241b4214296b1a4b172b4326451423054ba4296b563b263b372b362b43240314321643042304210b263b37240314321b263b37243914210a1947283b26393629162653261325132603292712130
private theorem box12112_17_gram637_checked : box12112_17_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram636_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram637_run (by decide +kernel)

private def box12112_17_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram636_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_17_gram638_run0 : Option (Grid 12) := box12112_17_gram638_run0Rows.map Grid.ofRows
private theorem box12112_17_gram638_run0_eq : (box12112_17_gram636_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_17_gram638_run0 := by decide +kernel

private theorem box12112_17_gram638_run : box12112_17_gram636_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_17_gram638_run0 :=
  box12112_17_gram638_run0_eq

def box12112_17_gram638 : Tree 12 := .close 1 0x8032
private theorem box12112_17_gram638_checked : box12112_17_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram636_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram638_run (by decide +kernel)

def box12112_17_gram636 : Tree 12 := .split 1 0x7285 2 3 (90802524470974) box12112_17_gram637 box12112_17_gram638
private theorem box12112_17_gram636_checked : box12112_17_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram634_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram636_run box12112_17_gram636_left_eq box12112_17_gram636_right_eq box12112_17_gram637_checked box12112_17_gram638_checked

def box12112_17_gram634 : Tree 12 := .split 10 0x752172857521b12051325120b063506365326032 2 8 (-133545209892516) box12112_17_gram635 box12112_17_gram636
private theorem box12112_17_gram634_checked : box12112_17_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram628_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram634_run box12112_17_gram634_left_eq box12112_17_gram634_right_eq box12112_17_gram635_checked box12112_17_gram636_checked

def box12112_17_gram628 : Tree 12 := .split 0 0x0 3 6 (87880863369495) box12112_17_gram629 box12112_17_gram634
private theorem box12112_17_gram628_checked : box12112_17_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram614_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram628_run box12112_17_gram628_left_eq box12112_17_gram628_right_eq box12112_17_gram629_checked box12112_17_gram634_checked

def box12112_17_gram614 : Tree 12 := .split 10 0x3210728361302130321042536582603282312130 3 6 (64034474783213) box12112_17_gram615 box12112_17_gram628
theorem box12112_17_gram614_checked : box12112_17_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram456_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram614_run box12112_17_gram614_left_eq box12112_17_gram614_right_eq box12112_17_gram615_checked box12112_17_gram628_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
