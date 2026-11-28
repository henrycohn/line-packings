module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram522_right.bind (run row12112Orientation.signs 12 0x321072832130321021306120321042536582603282312130))).map Grid.toRows)
private def box12112_20_gram710_run0 : Option (Grid 12) := box12112_20_gram710_run0Rows.map Grid.ofRows
private theorem box12112_20_gram710_run0_eq : (box12112_20_gram522_right.bind (run row12112Orientation.signs 12 0x321072832130321021306120321042536582603282312130)) = box12112_20_gram710_run0 := by decide +kernel

private theorem box12112_20_gram710_run : box12112_20_gram522_right.bind (run row12112Orientation.signs 12 0x321072832130321021306120321042536582603282312130) = box12112_20_gram710_run0 :=
  box12112_20_gram710_run0_eq

private def box12112_20_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram710_run0 0 0 3 6 (65107119712877) false).map Grid.toRows)
private def box12112_20_gram710_left : Option (Grid 12) := box12112_20_gram710_leftRows.map Grid.ofRows
private theorem box12112_20_gram710_left_eq : splitChild? row12112Orientation.signs box12112_20_gram710_run0 0 0 3 6 (65107119712877) false = box12112_20_gram710_left := by decide +kernel

private def box12112_20_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram710_run0 0 0 3 6 (65107119712877) true).map Grid.toRows)
private def box12112_20_gram710_right : Option (Grid 12) := box12112_20_gram710_rightRows.map Grid.ofRows
private theorem box12112_20_gram710_right_eq : splitChild? row12112Orientation.signs box12112_20_gram710_run0 0 0 3 6 (65107119712877) true = box12112_20_gram710_right := by decide +kernel

private theorem box12112_20_gram711_run : box12112_20_gram710_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram710_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram710_left

private def box12112_20_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram710_left 0 0 3 6 (41347146304805) false).map Grid.toRows)
private def box12112_20_gram711_left : Option (Grid 12) := box12112_20_gram711_leftRows.map Grid.ofRows
private theorem box12112_20_gram711_left_eq : splitChild? row12112Orientation.signs box12112_20_gram710_left 0 0 3 6 (41347146304805) false = box12112_20_gram711_left := by decide +kernel

private def box12112_20_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram710_left 0 0 3 6 (41347146304805) true).map Grid.toRows)
private def box12112_20_gram711_right : Option (Grid 12) := box12112_20_gram711_rightRows.map Grid.ofRows
private theorem box12112_20_gram711_right_eq : splitChild? row12112Orientation.signs box12112_20_gram710_left 0 0 3 6 (41347146304805) true = box12112_20_gram711_right := by decide +kernel

private def box12112_20_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram711_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_20_gram712_run0 : Option (Grid 12) := box12112_20_gram712_run0Rows.map Grid.ofRows
private theorem box12112_20_gram712_run0_eq : (box12112_20_gram711_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_20_gram712_run0 := by decide +kernel

private theorem box12112_20_gram712_run : box12112_20_gram711_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_20_gram712_run0 :=
  box12112_20_gram712_run0_eq

private def box12112_20_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram712_run0 0 0 2 8 (-133862878926476) false).map Grid.toRows)
private def box12112_20_gram712_left : Option (Grid 12) := box12112_20_gram712_leftRows.map Grid.ofRows
private theorem box12112_20_gram712_left_eq : splitChild? row12112Orientation.signs box12112_20_gram712_run0 0 0 2 8 (-133862878926476) false = box12112_20_gram712_left := by decide +kernel

private def box12112_20_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram712_run0 0 0 2 8 (-133862878926476) true).map Grid.toRows)
private def box12112_20_gram712_right : Option (Grid 12) := box12112_20_gram712_rightRows.map Grid.ofRows
private theorem box12112_20_gram712_right_eq : splitChild? row12112Orientation.signs box12112_20_gram712_run0 0 0 2 8 (-133862878926476) true = box12112_20_gram712_right := by decide +kernel

private def box12112_20_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram712_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram713_run0 : Option (Grid 12) := box12112_20_gram713_run0Rows.map Grid.ofRows
private theorem box12112_20_gram713_run0_eq : (box12112_20_gram712_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram713_run0 := by decide +kernel

private theorem box12112_20_gram713_run : box12112_20_gram712_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram713_run0 :=
  box12112_20_gram713_run0_eq

def box12112_20_gram713 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram713_checked : box12112_20_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram712_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram713_run (by decide +kernel)

private def box12112_20_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram712_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_20_gram714_run0 : Option (Grid 12) := box12112_20_gram714_run0Rows.map Grid.ofRows
private theorem box12112_20_gram714_run0_eq : (box12112_20_gram712_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_20_gram714_run0 := by decide +kernel

private theorem box12112_20_gram714_run : box12112_20_gram712_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_20_gram714_run0 :=
  box12112_20_gram714_run0_eq

private def box12112_20_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram714_run0 0 0 2 3 (91546020923727) false).map Grid.toRows)
private def box12112_20_gram714_left : Option (Grid 12) := box12112_20_gram714_leftRows.map Grid.ofRows
private theorem box12112_20_gram714_left_eq : splitChild? row12112Orientation.signs box12112_20_gram714_run0 0 0 2 3 (91546020923727) false = box12112_20_gram714_left := by decide +kernel

private def box12112_20_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram714_run0 0 0 2 3 (91546020923727) true).map Grid.toRows)
private def box12112_20_gram714_right : Option (Grid 12) := box12112_20_gram714_rightRows.map Grid.ofRows
private theorem box12112_20_gram714_right_eq : splitChild? row12112Orientation.signs box12112_20_gram714_run0 0 0 2 3 (91546020923727) true = box12112_20_gram714_right := by decide +kernel

private def box12112_20_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram714_left.bind (run row12112Orientation.signs 18 0x619464304063403143214210439140319382439192717283918393628132613292712130))).map Grid.toRows)
private def box12112_20_gram715_run0 : Option (Grid 12) := box12112_20_gram715_run0Rows.map Grid.ofRows
private theorem box12112_20_gram715_run0_eq : (box12112_20_gram714_left.bind (run row12112Orientation.signs 18 0x619464304063403143214210439140319382439192717283918393628132613292712130)) = box12112_20_gram715_run0 := by decide +kernel

private theorem box12112_20_gram715_run : box12112_20_gram714_left.bind (run row12112Orientation.signs 18 0x619464304063403143214210439140319382439192717283918393628132613292712130) = box12112_20_gram715_run0 :=
  box12112_20_gram715_run0_eq

def box12112_20_gram715 : Tree 12 := .close 18 0x619464304063403143214210439140319382439192717283918393628132613292712130
private theorem box12112_20_gram715_checked : box12112_20_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram714_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram715_run (by decide +kernel)

private def box12112_20_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram714_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram716_run0 : Option (Grid 12) := box12112_20_gram716_run0Rows.map Grid.ofRows
private theorem box12112_20_gram716_run0_eq : (box12112_20_gram714_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram716_run0 := by decide +kernel

private theorem box12112_20_gram716_run : box12112_20_gram714_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram716_run0 :=
  box12112_20_gram716_run0_eq

def box12112_20_gram716 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram716_checked : box12112_20_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram714_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram716_run (by decide +kernel)

def box12112_20_gram714 : Tree 12 := .split 1 0x7285 2 3 (91546020923727) box12112_20_gram715 box12112_20_gram716
private theorem box12112_20_gram714_checked : box12112_20_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram712_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram714_run box12112_20_gram714_left_eq box12112_20_gram714_right_eq box12112_20_gram715_checked box12112_20_gram716_checked

def box12112_20_gram712 : Tree 12 := .split 6 0x752151325120506365326032 2 8 (-133862878926476) box12112_20_gram713 box12112_20_gram714
private theorem box12112_20_gram712_checked : box12112_20_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram711_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram712_run box12112_20_gram712_left_eq box12112_20_gram712_right_eq box12112_20_gram713_checked box12112_20_gram714_checked

private def box12112_20_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram711_right.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032))).map Grid.toRows)
private def box12112_20_gram717_run0 : Option (Grid 12) := box12112_20_gram717_run0Rows.map Grid.ofRows
private theorem box12112_20_gram717_run0_eq : (box12112_20_gram711_right.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032)) = box12112_20_gram717_run0 := by decide +kernel

private theorem box12112_20_gram717_run : box12112_20_gram711_right.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032) = box12112_20_gram717_run0 :=
  box12112_20_gram717_run0_eq

private def box12112_20_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram717_run0 0 0 2 8 (-133862878926476) false).map Grid.toRows)
private def box12112_20_gram717_left : Option (Grid 12) := box12112_20_gram717_leftRows.map Grid.ofRows
private theorem box12112_20_gram717_left_eq : splitChild? row12112Orientation.signs box12112_20_gram717_run0 0 0 2 8 (-133862878926476) false = box12112_20_gram717_left := by decide +kernel

private def box12112_20_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram717_run0 0 0 2 8 (-133862878926476) true).map Grid.toRows)
private def box12112_20_gram717_right : Option (Grid 12) := box12112_20_gram717_rightRows.map Grid.ofRows
private theorem box12112_20_gram717_right_eq : splitChild? row12112Orientation.signs box12112_20_gram717_run0 0 0 2 8 (-133862878926476) true = box12112_20_gram717_right := by decide +kernel

private def box12112_20_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram717_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram718_run0 : Option (Grid 12) := box12112_20_gram718_run0Rows.map Grid.ofRows
private theorem box12112_20_gram718_run0_eq : (box12112_20_gram717_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram718_run0 := by decide +kernel

private theorem box12112_20_gram718_run : box12112_20_gram717_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram718_run0 :=
  box12112_20_gram718_run0_eq

def box12112_20_gram718 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram718_checked : box12112_20_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram717_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram718_run (by decide +kernel)

private def box12112_20_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram717_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_20_gram719_run0 : Option (Grid 12) := box12112_20_gram719_run0Rows.map Grid.ofRows
private theorem box12112_20_gram719_run0_eq : (box12112_20_gram717_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_20_gram719_run0 := by decide +kernel

private theorem box12112_20_gram719_run : box12112_20_gram717_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_20_gram719_run0 :=
  box12112_20_gram719_run0_eq

private def box12112_20_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram719_run0 0 0 2 3 (91546020923727) false).map Grid.toRows)
private def box12112_20_gram719_left : Option (Grid 12) := box12112_20_gram719_leftRows.map Grid.ofRows
private theorem box12112_20_gram719_left_eq : splitChild? row12112Orientation.signs box12112_20_gram719_run0 0 0 2 3 (91546020923727) false = box12112_20_gram719_left := by decide +kernel

private def box12112_20_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram719_run0 0 0 2 3 (91546020923727) true).map Grid.toRows)
private def box12112_20_gram719_right : Option (Grid 12) := box12112_20_gram719_rightRows.map Grid.ofRows
private theorem box12112_20_gram719_right_eq : splitChild? row12112Orientation.signs box12112_20_gram719_run0 0 0 2 3 (91546020923727) true = box12112_20_gram719_right := by decide +kernel

private def box12112_20_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram719_left.bind (run row12112Orientation.signs 18 0xb263b372b263b3724210b263b3724031b2634391728391839362b1628132613292712130))).map Grid.toRows)
private def box12112_20_gram720_run0 : Option (Grid 12) := box12112_20_gram720_run0Rows.map Grid.ofRows
private theorem box12112_20_gram720_run0_eq : (box12112_20_gram719_left.bind (run row12112Orientation.signs 18 0xb263b372b263b3724210b263b3724031b2634391728391839362b1628132613292712130)) = box12112_20_gram720_run0 := by decide +kernel

private theorem box12112_20_gram720_run : box12112_20_gram719_left.bind (run row12112Orientation.signs 18 0xb263b372b263b3724210b263b3724031b2634391728391839362b1628132613292712130) = box12112_20_gram720_run0 :=
  box12112_20_gram720_run0_eq

private def box12112_20_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram720_run0 0 0 3 6 (53227133008841) false).map Grid.toRows)
private def box12112_20_gram720_left : Option (Grid 12) := box12112_20_gram720_leftRows.map Grid.ofRows
private theorem box12112_20_gram720_left_eq : splitChild? row12112Orientation.signs box12112_20_gram720_run0 0 0 3 6 (53227133008841) false = box12112_20_gram720_left := by decide +kernel

private def box12112_20_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram720_run0 0 0 3 6 (53227133008841) true).map Grid.toRows)
private def box12112_20_gram720_right : Option (Grid 12) := box12112_20_gram720_rightRows.map Grid.ofRows
private theorem box12112_20_gram720_right_eq : splitChild? row12112Orientation.signs box12112_20_gram720_run0 0 0 3 6 (53227133008841) true = box12112_20_gram720_right := by decide +kernel

private def box12112_20_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram720_left.bind (run row12112Orientation.signs 9 0x619464304031432143919183936261326032))).map Grid.toRows)
private def box12112_20_gram721_run0 : Option (Grid 12) := box12112_20_gram721_run0Rows.map Grid.ofRows
private theorem box12112_20_gram721_run0_eq : (box12112_20_gram720_left.bind (run row12112Orientation.signs 9 0x619464304031432143919183936261326032)) = box12112_20_gram721_run0 := by decide +kernel

private theorem box12112_20_gram721_run : box12112_20_gram720_left.bind (run row12112Orientation.signs 9 0x619464304031432143919183936261326032) = box12112_20_gram721_run0 :=
  box12112_20_gram721_run0_eq

def box12112_20_gram721 : Tree 12 := .close 9 0x619464304031432143919183936261326032
private theorem box12112_20_gram721_checked : box12112_20_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram720_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram721_run (by decide +kernel)

private def box12112_20_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram720_right.bind (run row12112Orientation.signs 21 0xb241b42142304296b172b4324321643042304210b263b37240314321b263b3724391b263b37293626032))).map Grid.toRows)
private def box12112_20_gram722_run0 : Option (Grid 12) := box12112_20_gram722_run0Rows.map Grid.ofRows
private theorem box12112_20_gram722_run0_eq : (box12112_20_gram720_right.bind (run row12112Orientation.signs 21 0xb241b42142304296b172b4324321643042304210b263b37240314321b263b3724391b263b37293626032)) = box12112_20_gram722_run0 := by decide +kernel

private theorem box12112_20_gram722_run : box12112_20_gram720_right.bind (run row12112Orientation.signs 21 0xb241b42142304296b172b4324321643042304210b263b37240314321b263b3724391b263b37293626032) = box12112_20_gram722_run0 :=
  box12112_20_gram722_run0_eq

def box12112_20_gram722 : Tree 12 := .close 21 0xb241b42142304296b172b4324321643042304210b263b37240314321b263b3724391b263b37293626032
private theorem box12112_20_gram722_checked : box12112_20_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram720_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram722_run (by decide +kernel)

def box12112_20_gram720 : Tree 12 := .split 18 0xb263b372b263b3724210b263b3724031b2634391728391839362b1628132613292712130 3 6 (53227133008841) box12112_20_gram721 box12112_20_gram722
private theorem box12112_20_gram720_checked : box12112_20_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram719_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram720_run box12112_20_gram720_left_eq box12112_20_gram720_right_eq box12112_20_gram721_checked box12112_20_gram722_checked

private def box12112_20_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram719_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram723_run0 : Option (Grid 12) := box12112_20_gram723_run0Rows.map Grid.ofRows
private theorem box12112_20_gram723_run0_eq : (box12112_20_gram719_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram723_run0 := by decide +kernel

private theorem box12112_20_gram723_run : box12112_20_gram719_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram723_run0 :=
  box12112_20_gram723_run0_eq

def box12112_20_gram723 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram723_checked : box12112_20_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram719_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram723_run (by decide +kernel)

def box12112_20_gram719 : Tree 12 := .split 1 0x7285 2 3 (91546020923727) box12112_20_gram720 box12112_20_gram723
private theorem box12112_20_gram719_checked : box12112_20_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram717_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram719_run box12112_20_gram719_left_eq box12112_20_gram719_right_eq box12112_20_gram720_checked box12112_20_gram723_checked

def box12112_20_gram717 : Tree 12 := .split 8 0x75217285752151325120506365326032 2 8 (-133862878926476) box12112_20_gram718 box12112_20_gram719
private theorem box12112_20_gram717_checked : box12112_20_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram711_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram717_run box12112_20_gram717_left_eq box12112_20_gram717_right_eq box12112_20_gram718_checked box12112_20_gram719_checked

def box12112_20_gram711 : Tree 12 := .split 0 0x0 3 6 (41347146304805) box12112_20_gram712 box12112_20_gram717
private theorem box12112_20_gram711_checked : box12112_20_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram710_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram711_run box12112_20_gram711_left_eq box12112_20_gram711_right_eq box12112_20_gram712_checked box12112_20_gram717_checked

private theorem box12112_20_gram724_run : box12112_20_gram710_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram710_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram710_right

private def box12112_20_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram710_right 0 0 3 6 (88867093120948) false).map Grid.toRows)
private def box12112_20_gram724_left : Option (Grid 12) := box12112_20_gram724_leftRows.map Grid.ofRows
private theorem box12112_20_gram724_left_eq : splitChild? row12112Orientation.signs box12112_20_gram710_right 0 0 3 6 (88867093120948) false = box12112_20_gram724_left := by decide +kernel

private def box12112_20_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram710_right 0 0 3 6 (88867093120948) true).map Grid.toRows)
private def box12112_20_gram724_right : Option (Grid 12) := box12112_20_gram724_rightRows.map Grid.ofRows
private theorem box12112_20_gram724_right_eq : splitChild? row12112Orientation.signs box12112_20_gram710_right 0 0 3 6 (88867093120948) true = box12112_20_gram724_right := by decide +kernel

private def box12112_20_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram724_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_20_gram725_run0 : Option (Grid 12) := box12112_20_gram725_run0Rows.map Grid.ofRows
private theorem box12112_20_gram725_run0_eq : (box12112_20_gram724_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_20_gram725_run0 := by decide +kernel

private theorem box12112_20_gram725_run : box12112_20_gram724_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_20_gram725_run0 :=
  box12112_20_gram725_run0_eq

private def box12112_20_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram725_run0 0 0 2 8 (-133862878926476) false).map Grid.toRows)
private def box12112_20_gram725_left : Option (Grid 12) := box12112_20_gram725_leftRows.map Grid.ofRows
private theorem box12112_20_gram725_left_eq : splitChild? row12112Orientation.signs box12112_20_gram725_run0 0 0 2 8 (-133862878926476) false = box12112_20_gram725_left := by decide +kernel

private def box12112_20_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram725_run0 0 0 2 8 (-133862878926476) true).map Grid.toRows)
private def box12112_20_gram725_right : Option (Grid 12) := box12112_20_gram725_rightRows.map Grid.ofRows
private theorem box12112_20_gram725_right_eq : splitChild? row12112Orientation.signs box12112_20_gram725_run0 0 0 2 8 (-133862878926476) true = box12112_20_gram725_right := by decide +kernel

private def box12112_20_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram725_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram726_run0 : Option (Grid 12) := box12112_20_gram726_run0Rows.map Grid.ofRows
private theorem box12112_20_gram726_run0_eq : (box12112_20_gram725_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram726_run0 := by decide +kernel

private theorem box12112_20_gram726_run : box12112_20_gram725_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram726_run0 :=
  box12112_20_gram726_run0_eq

def box12112_20_gram726 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram726_checked : box12112_20_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram725_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram726_run (by decide +kernel)

private def box12112_20_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram725_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_20_gram727_run0 : Option (Grid 12) := box12112_20_gram727_run0Rows.map Grid.ofRows
private theorem box12112_20_gram727_run0_eq : (box12112_20_gram725_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_20_gram727_run0 := by decide +kernel

private theorem box12112_20_gram727_run : box12112_20_gram725_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_20_gram727_run0 :=
  box12112_20_gram727_run0_eq

private def box12112_20_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram727_run0 0 0 2 3 (91546020923727) false).map Grid.toRows)
private def box12112_20_gram727_left : Option (Grid 12) := box12112_20_gram727_leftRows.map Grid.ofRows
private theorem box12112_20_gram727_left_eq : splitChild? row12112Orientation.signs box12112_20_gram727_run0 0 0 2 3 (91546020923727) false = box12112_20_gram727_left := by decide +kernel

private def box12112_20_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram727_run0 0 0 2 3 (91546020923727) true).map Grid.toRows)
private def box12112_20_gram727_right : Option (Grid 12) := box12112_20_gram727_rightRows.map Grid.ofRows
private theorem box12112_20_gram727_right_eq : splitChild? row12112Orientation.signs box12112_20_gram727_run0 0 0 2 3 (91546020923727) true = box12112_20_gram727_right := by decide +kernel

private def box12112_20_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram727_left.bind (run row12112Orientation.signs 15 0xb263b3724210b263b372403143917283b2639362b1629162613292712130))).map Grid.toRows)
private def box12112_20_gram728_run0 : Option (Grid 12) := box12112_20_gram728_run0Rows.map Grid.ofRows
private theorem box12112_20_gram728_run0_eq : (box12112_20_gram727_left.bind (run row12112Orientation.signs 15 0xb263b3724210b263b372403143917283b2639362b1629162613292712130)) = box12112_20_gram728_run0 := by decide +kernel

private theorem box12112_20_gram728_run : box12112_20_gram727_left.bind (run row12112Orientation.signs 15 0xb263b3724210b263b372403143917283b2639362b1629162613292712130) = box12112_20_gram728_run0 :=
  box12112_20_gram728_run0_eq

private def box12112_20_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram728_run0 0 0 3 6 (76987106416912) false).map Grid.toRows)
private def box12112_20_gram728_left : Option (Grid 12) := box12112_20_gram728_leftRows.map Grid.ofRows
private theorem box12112_20_gram728_left_eq : splitChild? row12112Orientation.signs box12112_20_gram728_run0 0 0 3 6 (76987106416912) false = box12112_20_gram728_left := by decide +kernel

private def box12112_20_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram728_run0 0 0 3 6 (76987106416912) true).map Grid.toRows)
private def box12112_20_gram728_right : Option (Grid 12) := box12112_20_gram728_rightRows.map Grid.ofRows
private theorem box12112_20_gram728_right_eq : splitChild? row12112Orientation.signs box12112_20_gram728_run0 0 0 3 6 (76987106416912) true = box12112_20_gram728_right := by decide +kernel

private def box12112_20_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram728_left.bind (run row12112Orientation.signs 22 0xb241b42142304296b263b4324321643042304210b372b17240314321b263b3724391b263b372916261326032))).map Grid.toRows)
private def box12112_20_gram729_run0 : Option (Grid 12) := box12112_20_gram729_run0Rows.map Grid.ofRows
private theorem box12112_20_gram729_run0_eq : (box12112_20_gram728_left.bind (run row12112Orientation.signs 22 0xb241b42142304296b263b4324321643042304210b372b17240314321b263b3724391b263b372916261326032)) = box12112_20_gram729_run0 := by decide +kernel

private theorem box12112_20_gram729_run : box12112_20_gram728_left.bind (run row12112Orientation.signs 22 0xb241b42142304296b263b4324321643042304210b372b17240314321b263b3724391b263b372916261326032) = box12112_20_gram729_run0 :=
  box12112_20_gram729_run0_eq

def box12112_20_gram729 : Tree 12 := .close 22 0xb241b42142304296b263b4324321643042304210b372b17240314321b263b3724391b263b372916261326032
private theorem box12112_20_gram729_checked : box12112_20_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram728_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram729_run (by decide +kernel)

private def box12112_20_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram728_right.bind (run row12112Orientation.signs 19 0xb241b4214296b172b4324321643042304210b263b37240314321b263b3724391b26393626032))).map Grid.toRows)
private def box12112_20_gram730_run0 : Option (Grid 12) := box12112_20_gram730_run0Rows.map Grid.ofRows
private theorem box12112_20_gram730_run0_eq : (box12112_20_gram728_right.bind (run row12112Orientation.signs 19 0xb241b4214296b172b4324321643042304210b263b37240314321b263b3724391b26393626032)) = box12112_20_gram730_run0 := by decide +kernel

private theorem box12112_20_gram730_run : box12112_20_gram728_right.bind (run row12112Orientation.signs 19 0xb241b4214296b172b4324321643042304210b263b37240314321b263b3724391b26393626032) = box12112_20_gram730_run0 :=
  box12112_20_gram730_run0_eq

def box12112_20_gram730 : Tree 12 := .close 19 0xb241b4214296b172b4324321643042304210b263b37240314321b263b3724391b26393626032
private theorem box12112_20_gram730_checked : box12112_20_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram728_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram730_run (by decide +kernel)

def box12112_20_gram728 : Tree 12 := .split 15 0xb263b3724210b263b372403143917283b2639362b1629162613292712130 3 6 (76987106416912) box12112_20_gram729 box12112_20_gram730
private theorem box12112_20_gram728_checked : box12112_20_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram727_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram728_run box12112_20_gram728_left_eq box12112_20_gram728_right_eq box12112_20_gram729_checked box12112_20_gram730_checked

private def box12112_20_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram727_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram731_run0 : Option (Grid 12) := box12112_20_gram731_run0Rows.map Grid.ofRows
private theorem box12112_20_gram731_run0_eq : (box12112_20_gram727_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram731_run0 := by decide +kernel

private theorem box12112_20_gram731_run : box12112_20_gram727_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram731_run0 :=
  box12112_20_gram731_run0_eq

def box12112_20_gram731 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram731_checked : box12112_20_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram727_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram731_run (by decide +kernel)

def box12112_20_gram727 : Tree 12 := .split 1 0x7285 2 3 (91546020923727) box12112_20_gram728 box12112_20_gram731
private theorem box12112_20_gram727_checked : box12112_20_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram725_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram727_run box12112_20_gram727_left_eq box12112_20_gram727_right_eq box12112_20_gram728_checked box12112_20_gram731_checked

def box12112_20_gram725 : Tree 12 := .split 6 0x752151325120506365326032 2 8 (-133862878926476) box12112_20_gram726 box12112_20_gram727
private theorem box12112_20_gram725_checked : box12112_20_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram724_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram725_run box12112_20_gram725_left_eq box12112_20_gram725_right_eq box12112_20_gram726_checked box12112_20_gram727_checked

private def box12112_20_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram724_right.bind (run row12112Orientation.signs 12 0xb3877521b1207285b863b063752151325120506365326032))).map Grid.toRows)
private def box12112_20_gram732_run0 : Option (Grid 12) := box12112_20_gram732_run0Rows.map Grid.ofRows
private theorem box12112_20_gram732_run0_eq : (box12112_20_gram724_right.bind (run row12112Orientation.signs 12 0xb3877521b1207285b863b063752151325120506365326032)) = box12112_20_gram732_run0 := by decide +kernel

private theorem box12112_20_gram732_run : box12112_20_gram724_right.bind (run row12112Orientation.signs 12 0xb3877521b1207285b863b063752151325120506365326032) = box12112_20_gram732_run0 :=
  box12112_20_gram732_run0_eq

private def box12112_20_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram732_run0 0 0 2 8 (-133862878926476) false).map Grid.toRows)
private def box12112_20_gram732_left : Option (Grid 12) := box12112_20_gram732_leftRows.map Grid.ofRows
private theorem box12112_20_gram732_left_eq : splitChild? row12112Orientation.signs box12112_20_gram732_run0 0 0 2 8 (-133862878926476) false = box12112_20_gram732_left := by decide +kernel

private def box12112_20_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram732_run0 0 0 2 8 (-133862878926476) true).map Grid.toRows)
private def box12112_20_gram732_right : Option (Grid 12) := box12112_20_gram732_rightRows.map Grid.ofRows
private theorem box12112_20_gram732_right_eq : splitChild? row12112Orientation.signs box12112_20_gram732_run0 0 0 2 8 (-133862878926476) true = box12112_20_gram732_right := by decide +kernel

private def box12112_20_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram732_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram733_run0 : Option (Grid 12) := box12112_20_gram733_run0Rows.map Grid.ofRows
private theorem box12112_20_gram733_run0_eq : (box12112_20_gram732_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram733_run0 := by decide +kernel

private theorem box12112_20_gram733_run : box12112_20_gram732_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram733_run0 :=
  box12112_20_gram733_run0_eq

def box12112_20_gram733 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram733_checked : box12112_20_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram732_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram733_run (by decide +kernel)

private def box12112_20_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram732_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863))).map Grid.toRows)
private def box12112_20_gram734_run0 : Option (Grid 12) := box12112_20_gram734_run0Rows.map Grid.ofRows
private theorem box12112_20_gram734_run0_eq : (box12112_20_gram732_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863)) = box12112_20_gram734_run0 := by decide +kernel

private theorem box12112_20_gram734_run : box12112_20_gram732_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863) = box12112_20_gram734_run0 :=
  box12112_20_gram734_run0_eq

private def box12112_20_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram734_run0 0 0 2 3 (91546020923727) false).map Grid.toRows)
private def box12112_20_gram734_left : Option (Grid 12) := box12112_20_gram734_leftRows.map Grid.ofRows
private theorem box12112_20_gram734_left_eq : splitChild? row12112Orientation.signs box12112_20_gram734_run0 0 0 2 3 (91546020923727) false = box12112_20_gram734_left := by decide +kernel

private def box12112_20_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram734_run0 0 0 2 3 (91546020923727) true).map Grid.toRows)
private def box12112_20_gram734_right : Option (Grid 12) := box12112_20_gram734_rightRows.map Grid.ofRows
private theorem box12112_20_gram734_right_eq : splitChild? row12112Orientation.signs box12112_20_gram734_run0 0 0 2 3 (91546020923727) true = box12112_20_gram734_right := by decide +kernel

private def box12112_20_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram734_left.bind (run row12112Orientation.signs 32 0xb241b42142304296b172b4326451403154bab563b263b372b362b432432142304210b263b372b36240314321b263b372b362439142107283b263b372b3629362916265326132513292712130))).map Grid.toRows)
private def box12112_20_gram735_run0 : Option (Grid 12) := box12112_20_gram735_run0Rows.map Grid.ofRows
private theorem box12112_20_gram735_run0_eq : (box12112_20_gram734_left.bind (run row12112Orientation.signs 32 0xb241b42142304296b172b4326451403154bab563b263b372b362b432432142304210b263b372b36240314321b263b372b362439142107283b263b372b3629362916265326132513292712130)) = box12112_20_gram735_run0 := by decide +kernel

private def box12112_20_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram735_run0.bind (run row12112Orientation.signs 6 0xb241b42142304296b172b432))).map Grid.toRows)
private def box12112_20_gram735_run32 : Option (Grid 12) := box12112_20_gram735_run32Rows.map Grid.ofRows
private theorem box12112_20_gram735_run32_eq : (box12112_20_gram735_run0.bind (run row12112Orientation.signs 6 0xb241b42142304296b172b432)) = box12112_20_gram735_run32 := by decide +kernel

private theorem box12112_20_gram735_run : box12112_20_gram734_left.bind (run row12112Orientation.signs 38 0xb241b42142304296b172b4326451403154bab563b263b372b362b432432142304210b263b372b36240314321b263b372b362439142107283b263b372b3629362916265326132513292712130) = box12112_20_gram735_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb241b42142304296b172b4326451403154bab563b263b372b362b432432142304210b263b372b36240314321b263b372b362439142107283b263b372b3629362916265326132513292712130 box12112_20_gram735_run0_eq (box12112_20_gram735_run32_eq)

def box12112_20_gram735 : Tree 12 := .close 38 0xb241b42142304296b172b4326451403154bab563b263b372b362b432432142304210b263b372b36240314321b263b372b362439142107283b263b372b3629362916265326132513292712130
private theorem box12112_20_gram735_checked : box12112_20_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram734_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram735_run (by decide +kernel)

private def box12112_20_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram734_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram736_run0 : Option (Grid 12) := box12112_20_gram736_run0Rows.map Grid.ofRows
private theorem box12112_20_gram736_run0_eq : (box12112_20_gram734_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram736_run0 := by decide +kernel

private theorem box12112_20_gram736_run : box12112_20_gram734_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram736_run0 :=
  box12112_20_gram736_run0_eq

def box12112_20_gram736 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram736_checked : box12112_20_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram734_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram736_run (by decide +kernel)

def box12112_20_gram734 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3877285b863 2 3 (91546020923727) box12112_20_gram735 box12112_20_gram736
private theorem box12112_20_gram734_checked : box12112_20_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram732_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram734_run box12112_20_gram734_left_eq box12112_20_gram734_right_eq box12112_20_gram735_checked box12112_20_gram736_checked

def box12112_20_gram732 : Tree 12 := .split 12 0xb3877521b1207285b863b063752151325120506365326032 2 8 (-133862878926476) box12112_20_gram733 box12112_20_gram734
private theorem box12112_20_gram732_checked : box12112_20_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram724_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram732_run box12112_20_gram732_left_eq box12112_20_gram732_right_eq box12112_20_gram733_checked box12112_20_gram734_checked

def box12112_20_gram724 : Tree 12 := .split 0 0x0 3 6 (88867093120948) box12112_20_gram725 box12112_20_gram732
private theorem box12112_20_gram724_checked : box12112_20_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram710_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram724_run box12112_20_gram724_left_eq box12112_20_gram724_right_eq box12112_20_gram725_checked box12112_20_gram732_checked

def box12112_20_gram710 : Tree 12 := .split 12 0x321072832130321021306120321042536582603282312130 3 6 (65107119712877) box12112_20_gram711 box12112_20_gram724
theorem box12112_20_gram710_checked : box12112_20_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram522_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram710_run box12112_20_gram710_left_eq box12112_20_gram710_right_eq box12112_20_gram711_checked box12112_20_gram724_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
