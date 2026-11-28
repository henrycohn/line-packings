module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram542_right.bind (run row12112Orientation.signs 13 0x9172213032107283213061203210425365826032823172302130))).map Grid.toRows)
private def box12112_21_gram738_run0 : Option (Grid 12) := box12112_21_gram738_run0Rows.map Grid.ofRows
private theorem box12112_21_gram738_run0_eq : (box12112_21_gram542_right.bind (run row12112Orientation.signs 13 0x9172213032107283213061203210425365826032823172302130)) = box12112_21_gram738_run0 := by decide +kernel

private theorem box12112_21_gram738_run : box12112_21_gram542_right.bind (run row12112Orientation.signs 13 0x9172213032107283213061203210425365826032823172302130) = box12112_21_gram738_run0 :=
  box12112_21_gram738_run0_eq

private def box12112_21_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram738_run0 0 0 3 6 (65466274463128) false).map Grid.toRows)
private def box12112_21_gram738_left : Option (Grid 12) := box12112_21_gram738_leftRows.map Grid.ofRows
private theorem box12112_21_gram738_left_eq : splitChild? row12112Orientation.signs box12112_21_gram738_run0 0 0 3 6 (65466274463128) false = box12112_21_gram738_left := by decide +kernel

private def box12112_21_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram738_run0 0 0 3 6 (65466274463128) true).map Grid.toRows)
private def box12112_21_gram738_right : Option (Grid 12) := box12112_21_gram738_rightRows.map Grid.ofRows
private theorem box12112_21_gram738_right_eq : splitChild? row12112Orientation.signs box12112_21_gram738_run0 0 0 3 6 (65466274463128) true = box12112_21_gram738_right := by decide +kernel

private theorem box12112_21_gram739_run : box12112_21_gram738_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram738_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram738_left

private def box12112_21_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram738_left 0 0 3 6 (41735373854520) false).map Grid.toRows)
private def box12112_21_gram739_left : Option (Grid 12) := box12112_21_gram739_leftRows.map Grid.ofRows
private theorem box12112_21_gram739_left_eq : splitChild? row12112Orientation.signs box12112_21_gram738_left 0 0 3 6 (41735373854520) false = box12112_21_gram739_left := by decide +kernel

private def box12112_21_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram738_left 0 0 3 6 (41735373854520) true).map Grid.toRows)
private def box12112_21_gram739_right : Option (Grid 12) := box12112_21_gram739_rightRows.map Grid.ofRows
private theorem box12112_21_gram739_right_eq : splitChild? row12112Orientation.signs box12112_21_gram738_left 0 0 3 6 (41735373854520) true = box12112_21_gram739_right := by decide +kernel

private def box12112_21_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram739_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_21_gram740_run0 : Option (Grid 12) := box12112_21_gram740_run0Rows.map Grid.ofRows
private theorem box12112_21_gram740_run0_eq : (box12112_21_gram739_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_21_gram740_run0 := by decide +kernel

private theorem box12112_21_gram740_run : box12112_21_gram739_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_21_gram740_run0 :=
  box12112_21_gram740_run0_eq

private def box12112_21_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram740_run0 0 0 2 8 (-133964077045806) false).map Grid.toRows)
private def box12112_21_gram740_left : Option (Grid 12) := box12112_21_gram740_leftRows.map Grid.ofRows
private theorem box12112_21_gram740_left_eq : splitChild? row12112Orientation.signs box12112_21_gram740_run0 0 0 2 8 (-133964077045806) false = box12112_21_gram740_left := by decide +kernel

private def box12112_21_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram740_run0 0 0 2 8 (-133964077045806) true).map Grid.toRows)
private def box12112_21_gram740_right : Option (Grid 12) := box12112_21_gram740_rightRows.map Grid.ofRows
private theorem box12112_21_gram740_right_eq : splitChild? row12112Orientation.signs box12112_21_gram740_run0 0 0 2 8 (-133964077045806) true = box12112_21_gram740_right := by decide +kernel

private def box12112_21_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram740_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram741_run0 : Option (Grid 12) := box12112_21_gram741_run0Rows.map Grid.ofRows
private theorem box12112_21_gram741_run0_eq : (box12112_21_gram740_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram741_run0 := by decide +kernel

private theorem box12112_21_gram741_run : box12112_21_gram740_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram741_run0 :=
  box12112_21_gram741_run0_eq

def box12112_21_gram741 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram741_checked : box12112_21_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram740_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram741_run (by decide +kernel)

private def box12112_21_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram740_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_21_gram742_run0 : Option (Grid 12) := box12112_21_gram742_run0Rows.map Grid.ofRows
private theorem box12112_21_gram742_run0_eq : (box12112_21_gram740_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_21_gram742_run0 := by decide +kernel

private theorem box12112_21_gram742_run : box12112_21_gram740_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_21_gram742_run0 :=
  box12112_21_gram742_run0_eq

private def box12112_21_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram742_run0 0 0 2 3 (91794181762211) false).map Grid.toRows)
private def box12112_21_gram742_left : Option (Grid 12) := box12112_21_gram742_leftRows.map Grid.ofRows
private theorem box12112_21_gram742_left_eq : splitChild? row12112Orientation.signs box12112_21_gram742_run0 0 0 2 3 (91794181762211) false = box12112_21_gram742_left := by decide +kernel

private def box12112_21_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram742_run0 0 0 2 3 (91794181762211) true).map Grid.toRows)
private def box12112_21_gram742_right : Option (Grid 12) := box12112_21_gram742_rightRows.map Grid.ofRows
private theorem box12112_21_gram742_right_eq : splitChild? row12112Orientation.signs box12112_21_gram742_run0 0 0 2 3 (91794181762211) true = box12112_21_gram742_right := by decide +kernel

private def box12112_21_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram742_left.bind (run row12112Orientation.signs 18 0x619464304031432142104391403193824391927172839183936281326132603292712130))).map Grid.toRows)
private def box12112_21_gram743_run0 : Option (Grid 12) := box12112_21_gram743_run0Rows.map Grid.ofRows
private theorem box12112_21_gram743_run0_eq : (box12112_21_gram742_left.bind (run row12112Orientation.signs 18 0x619464304031432142104391403193824391927172839183936281326132603292712130)) = box12112_21_gram743_run0 := by decide +kernel

private theorem box12112_21_gram743_run : box12112_21_gram742_left.bind (run row12112Orientation.signs 18 0x619464304031432142104391403193824391927172839183936281326132603292712130) = box12112_21_gram743_run0 :=
  box12112_21_gram743_run0_eq

def box12112_21_gram743 : Tree 12 := .close 18 0x619464304031432142104391403193824391927172839183936281326132603292712130
private theorem box12112_21_gram743_checked : box12112_21_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram742_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram743_run (by decide +kernel)

private def box12112_21_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram742_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram744_run0 : Option (Grid 12) := box12112_21_gram744_run0Rows.map Grid.ofRows
private theorem box12112_21_gram744_run0_eq : (box12112_21_gram742_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram744_run0 := by decide +kernel

private theorem box12112_21_gram744_run : box12112_21_gram742_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram744_run0 :=
  box12112_21_gram744_run0_eq

def box12112_21_gram744 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram744_checked : box12112_21_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram742_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram744_run (by decide +kernel)

def box12112_21_gram742 : Tree 12 := .split 1 0x7285 2 3 (91794181762211) box12112_21_gram743 box12112_21_gram744
private theorem box12112_21_gram742_checked : box12112_21_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram740_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram742_run box12112_21_gram742_left_eq box12112_21_gram742_right_eq box12112_21_gram743_checked box12112_21_gram744_checked

def box12112_21_gram740 : Tree 12 := .split 6 0x752151325120506365326032 2 8 (-133964077045806) box12112_21_gram741 box12112_21_gram742
private theorem box12112_21_gram740_checked : box12112_21_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram739_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram740_run box12112_21_gram740_left_eq box12112_21_gram740_right_eq box12112_21_gram741_checked box12112_21_gram742_checked

private def box12112_21_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram739_right.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032))).map Grid.toRows)
private def box12112_21_gram745_run0 : Option (Grid 12) := box12112_21_gram745_run0Rows.map Grid.ofRows
private theorem box12112_21_gram745_run0_eq : (box12112_21_gram739_right.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032)) = box12112_21_gram745_run0 := by decide +kernel

private theorem box12112_21_gram745_run : box12112_21_gram739_right.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032) = box12112_21_gram745_run0 :=
  box12112_21_gram745_run0_eq

private def box12112_21_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram745_run0 0 0 2 8 (-133964077045806) false).map Grid.toRows)
private def box12112_21_gram745_left : Option (Grid 12) := box12112_21_gram745_leftRows.map Grid.ofRows
private theorem box12112_21_gram745_left_eq : splitChild? row12112Orientation.signs box12112_21_gram745_run0 0 0 2 8 (-133964077045806) false = box12112_21_gram745_left := by decide +kernel

private def box12112_21_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram745_run0 0 0 2 8 (-133964077045806) true).map Grid.toRows)
private def box12112_21_gram745_right : Option (Grid 12) := box12112_21_gram745_rightRows.map Grid.ofRows
private theorem box12112_21_gram745_right_eq : splitChild? row12112Orientation.signs box12112_21_gram745_run0 0 0 2 8 (-133964077045806) true = box12112_21_gram745_right := by decide +kernel

private def box12112_21_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram745_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram746_run0 : Option (Grid 12) := box12112_21_gram746_run0Rows.map Grid.ofRows
private theorem box12112_21_gram746_run0_eq : (box12112_21_gram745_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram746_run0 := by decide +kernel

private theorem box12112_21_gram746_run : box12112_21_gram745_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram746_run0 :=
  box12112_21_gram746_run0_eq

def box12112_21_gram746 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram746_checked : box12112_21_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram745_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram746_run (by decide +kernel)

private def box12112_21_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram745_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_21_gram747_run0 : Option (Grid 12) := box12112_21_gram747_run0Rows.map Grid.ofRows
private theorem box12112_21_gram747_run0_eq : (box12112_21_gram745_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_21_gram747_run0 := by decide +kernel

private theorem box12112_21_gram747_run : box12112_21_gram745_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_21_gram747_run0 :=
  box12112_21_gram747_run0_eq

private def box12112_21_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram747_run0 0 0 2 3 (91794181762211) false).map Grid.toRows)
private def box12112_21_gram747_left : Option (Grid 12) := box12112_21_gram747_leftRows.map Grid.ofRows
private theorem box12112_21_gram747_left_eq : splitChild? row12112Orientation.signs box12112_21_gram747_run0 0 0 2 3 (91794181762211) false = box12112_21_gram747_left := by decide +kernel

private def box12112_21_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram747_run0 0 0 2 3 (91794181762211) true).map Grid.toRows)
private def box12112_21_gram747_right : Option (Grid 12) := box12112_21_gram747_rightRows.map Grid.ofRows
private theorem box12112_21_gram747_right_eq : splitChild? row12112Orientation.signs box12112_21_gram747_run0 0 0 2 3 (91794181762211) true = box12112_21_gram747_right := by decide +kernel

private def box12112_21_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram747_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263936292717283b162813261322130))).map Grid.toRows)
private def box12112_21_gram748_run0 : Option (Grid 12) := box12112_21_gram748_run0Rows.map Grid.ofRows
private theorem box12112_21_gram748_run0_eq : (box12112_21_gram747_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263936292717283b162813261322130)) = box12112_21_gram748_run0 := by decide +kernel

private theorem box12112_21_gram748_run : box12112_21_gram747_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263936292717283b162813261322130) = box12112_21_gram748_run0 :=
  box12112_21_gram748_run0_eq

private def box12112_21_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram748_run0 0 0 3 6 (53600824158824) false).map Grid.toRows)
private def box12112_21_gram748_left : Option (Grid 12) := box12112_21_gram748_leftRows.map Grid.ofRows
private theorem box12112_21_gram748_left_eq : splitChild? row12112Orientation.signs box12112_21_gram748_run0 0 0 3 6 (53600824158824) false = box12112_21_gram748_left := by decide +kernel

private def box12112_21_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram748_run0 0 0 3 6 (53600824158824) true).map Grid.toRows)
private def box12112_21_gram748_right : Option (Grid 12) := box12112_21_gram748_rightRows.map Grid.ofRows
private theorem box12112_21_gram748_right_eq : splitChild? row12112Orientation.signs box12112_21_gram748_run0 0 0 3 6 (53600824158824) true = box12112_21_gram748_right := by decide +kernel

private def box12112_21_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram748_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143919183936261326032))).map Grid.toRows)
private def box12112_21_gram749_run0 : Option (Grid 12) := box12112_21_gram749_run0Rows.map Grid.ofRows
private theorem box12112_21_gram749_run0_eq : (box12112_21_gram748_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143919183936261326032)) = box12112_21_gram749_run0 := by decide +kernel

private theorem box12112_21_gram749_run : box12112_21_gram748_left.bind (run row12112Orientation.signs 10 0x6194643040634031432143919183936261326032) = box12112_21_gram749_run0 :=
  box12112_21_gram749_run0_eq

def box12112_21_gram749 : Tree 12 := .close 10 0x6194643040634031432143919183936261326032
private theorem box12112_21_gram749_checked : box12112_21_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram748_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram749_run (by decide +kernel)

private def box12112_21_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram748_right.bind (run row12112Orientation.signs 23 0xb241b42142304296b263b372b172b4324321643042304210b263b37240314321b263b3724391b263b37293626032))).map Grid.toRows)
private def box12112_21_gram750_run0 : Option (Grid 12) := box12112_21_gram750_run0Rows.map Grid.ofRows
private theorem box12112_21_gram750_run0_eq : (box12112_21_gram748_right.bind (run row12112Orientation.signs 23 0xb241b42142304296b263b372b172b4324321643042304210b263b37240314321b263b3724391b263b37293626032)) = box12112_21_gram750_run0 := by decide +kernel

private theorem box12112_21_gram750_run : box12112_21_gram748_right.bind (run row12112Orientation.signs 23 0xb241b42142304296b263b372b172b4324321643042304210b263b37240314321b263b3724391b263b37293626032) = box12112_21_gram750_run0 :=
  box12112_21_gram750_run0_eq

def box12112_21_gram750 : Tree 12 := .close 23 0xb241b42142304296b263b372b172b4324321643042304210b263b37240314321b263b3724391b263b37293626032
private theorem box12112_21_gram750_checked : box12112_21_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram748_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram750_run (by decide +kernel)

def box12112_21_gram748 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263936292717283b162813261322130 3 6 (53600824158824) box12112_21_gram749 box12112_21_gram750
private theorem box12112_21_gram748_checked : box12112_21_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram747_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram748_run box12112_21_gram748_left_eq box12112_21_gram748_right_eq box12112_21_gram749_checked box12112_21_gram750_checked

private def box12112_21_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram747_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram751_run0 : Option (Grid 12) := box12112_21_gram751_run0Rows.map Grid.ofRows
private theorem box12112_21_gram751_run0_eq : (box12112_21_gram747_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram751_run0 := by decide +kernel

private theorem box12112_21_gram751_run : box12112_21_gram747_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram751_run0 :=
  box12112_21_gram751_run0_eq

def box12112_21_gram751 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram751_checked : box12112_21_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram747_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram751_run (by decide +kernel)

def box12112_21_gram747 : Tree 12 := .split 1 0x7285 2 3 (91794181762211) box12112_21_gram748 box12112_21_gram751
private theorem box12112_21_gram747_checked : box12112_21_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram745_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram747_run box12112_21_gram747_left_eq box12112_21_gram747_right_eq box12112_21_gram748_checked box12112_21_gram751_checked

def box12112_21_gram745 : Tree 12 := .split 8 0x75217285752151325120506365326032 2 8 (-133964077045806) box12112_21_gram746 box12112_21_gram747
private theorem box12112_21_gram745_checked : box12112_21_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram739_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram745_run box12112_21_gram745_left_eq box12112_21_gram745_right_eq box12112_21_gram746_checked box12112_21_gram747_checked

def box12112_21_gram739 : Tree 12 := .split 0 0x0 3 6 (41735373854520) box12112_21_gram740 box12112_21_gram745
private theorem box12112_21_gram739_checked : box12112_21_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram738_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram739_run box12112_21_gram739_left_eq box12112_21_gram739_right_eq box12112_21_gram740_checked box12112_21_gram745_checked

private theorem box12112_21_gram752_run : box12112_21_gram738_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram738_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram738_right

private def box12112_21_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram738_right 0 0 3 6 (89197175071735) false).map Grid.toRows)
private def box12112_21_gram752_left : Option (Grid 12) := box12112_21_gram752_leftRows.map Grid.ofRows
private theorem box12112_21_gram752_left_eq : splitChild? row12112Orientation.signs box12112_21_gram738_right 0 0 3 6 (89197175071735) false = box12112_21_gram752_left := by decide +kernel

private def box12112_21_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram738_right 0 0 3 6 (89197175071735) true).map Grid.toRows)
private def box12112_21_gram752_right : Option (Grid 12) := box12112_21_gram752_rightRows.map Grid.ofRows
private theorem box12112_21_gram752_right_eq : splitChild? row12112Orientation.signs box12112_21_gram738_right 0 0 3 6 (89197175071735) true = box12112_21_gram752_right := by decide +kernel

private def box12112_21_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram752_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_21_gram753_run0 : Option (Grid 12) := box12112_21_gram753_run0Rows.map Grid.ofRows
private theorem box12112_21_gram753_run0_eq : (box12112_21_gram752_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_21_gram753_run0 := by decide +kernel

private theorem box12112_21_gram753_run : box12112_21_gram752_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_21_gram753_run0 :=
  box12112_21_gram753_run0_eq

private def box12112_21_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram753_run0 0 0 2 8 (-133964077045806) false).map Grid.toRows)
private def box12112_21_gram753_left : Option (Grid 12) := box12112_21_gram753_leftRows.map Grid.ofRows
private theorem box12112_21_gram753_left_eq : splitChild? row12112Orientation.signs box12112_21_gram753_run0 0 0 2 8 (-133964077045806) false = box12112_21_gram753_left := by decide +kernel

private def box12112_21_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram753_run0 0 0 2 8 (-133964077045806) true).map Grid.toRows)
private def box12112_21_gram753_right : Option (Grid 12) := box12112_21_gram753_rightRows.map Grid.ofRows
private theorem box12112_21_gram753_right_eq : splitChild? row12112Orientation.signs box12112_21_gram753_run0 0 0 2 8 (-133964077045806) true = box12112_21_gram753_right := by decide +kernel

private def box12112_21_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram753_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram754_run0 : Option (Grid 12) := box12112_21_gram754_run0Rows.map Grid.ofRows
private theorem box12112_21_gram754_run0_eq : (box12112_21_gram753_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram754_run0 := by decide +kernel

private theorem box12112_21_gram754_run : box12112_21_gram753_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram754_run0 :=
  box12112_21_gram754_run0_eq

def box12112_21_gram754 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram754_checked : box12112_21_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram753_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram754_run (by decide +kernel)

private def box12112_21_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram753_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_21_gram755_run0 : Option (Grid 12) := box12112_21_gram755_run0Rows.map Grid.ofRows
private theorem box12112_21_gram755_run0_eq : (box12112_21_gram753_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_21_gram755_run0 := by decide +kernel

private theorem box12112_21_gram755_run : box12112_21_gram753_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_21_gram755_run0 :=
  box12112_21_gram755_run0_eq

private def box12112_21_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram755_run0 0 0 2 3 (91794181762211) false).map Grid.toRows)
private def box12112_21_gram755_left : Option (Grid 12) := box12112_21_gram755_leftRows.map Grid.ofRows
private theorem box12112_21_gram755_left_eq : splitChild? row12112Orientation.signs box12112_21_gram755_run0 0 0 2 3 (91794181762211) false = box12112_21_gram755_left := by decide +kernel

private def box12112_21_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram755_run0 0 0 2 3 (91794181762211) true).map Grid.toRows)
private def box12112_21_gram755_right : Option (Grid 12) := box12112_21_gram755_rightRows.map Grid.ofRows
private theorem box12112_21_gram755_right_eq : splitChild? row12112Orientation.signs box12112_21_gram755_run0 0 0 2 3 (91794181762211) true = box12112_21_gram755_right := by decide +kernel

private def box12112_21_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram755_left.bind (run row12112Orientation.signs 15 0xb263b372b263b37242104031b263439172839362b1629162613292712130))).map Grid.toRows)
private def box12112_21_gram756_run0 : Option (Grid 12) := box12112_21_gram756_run0Rows.map Grid.ofRows
private theorem box12112_21_gram756_run0_eq : (box12112_21_gram755_left.bind (run row12112Orientation.signs 15 0xb263b372b263b37242104031b263439172839362b1629162613292712130)) = box12112_21_gram756_run0 := by decide +kernel

private theorem box12112_21_gram756_run : box12112_21_gram755_left.bind (run row12112Orientation.signs 15 0xb263b372b263b37242104031b263439172839362b1629162613292712130) = box12112_21_gram756_run0 :=
  box12112_21_gram756_run0_eq

private def box12112_21_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram756_run0 0 0 3 6 (77331724767431) false).map Grid.toRows)
private def box12112_21_gram756_left : Option (Grid 12) := box12112_21_gram756_leftRows.map Grid.ofRows
private theorem box12112_21_gram756_left_eq : splitChild? row12112Orientation.signs box12112_21_gram756_run0 0 0 3 6 (77331724767431) false = box12112_21_gram756_left := by decide +kernel

private def box12112_21_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram756_run0 0 0 3 6 (77331724767431) true).map Grid.toRows)
private def box12112_21_gram756_right : Option (Grid 12) := box12112_21_gram756_rightRows.map Grid.ofRows
private theorem box12112_21_gram756_right_eq : splitChild? row12112Orientation.signs box12112_21_gram756_run0 0 0 3 6 (77331724767431) true = box12112_21_gram756_right := by decide +kernel

private def box12112_21_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram756_left.bind (run row12112Orientation.signs 21 0xb241b42142304296b172b4324321643042304210b263b37240314321b263b3724391b263916261326032))).map Grid.toRows)
private def box12112_21_gram757_run0 : Option (Grid 12) := box12112_21_gram757_run0Rows.map Grid.ofRows
private theorem box12112_21_gram757_run0_eq : (box12112_21_gram756_left.bind (run row12112Orientation.signs 21 0xb241b42142304296b172b4324321643042304210b263b37240314321b263b3724391b263916261326032)) = box12112_21_gram757_run0 := by decide +kernel

private theorem box12112_21_gram757_run : box12112_21_gram756_left.bind (run row12112Orientation.signs 21 0xb241b42142304296b172b4324321643042304210b263b37240314321b263b3724391b263916261326032) = box12112_21_gram757_run0 :=
  box12112_21_gram757_run0_eq

def box12112_21_gram757 : Tree 12 := .close 21 0xb241b42142304296b172b4324321643042304210b263b37240314321b263b3724391b263916261326032
private theorem box12112_21_gram757_checked : box12112_21_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram756_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram757_run (by decide +kernel)

private def box12112_21_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram756_right.bind (run row12112Orientation.signs 21 0xb241b42142304296b172b432432164304210b263b37240314321b263b3724391b263b372916261326032))).map Grid.toRows)
private def box12112_21_gram758_run0 : Option (Grid 12) := box12112_21_gram758_run0Rows.map Grid.ofRows
private theorem box12112_21_gram758_run0_eq : (box12112_21_gram756_right.bind (run row12112Orientation.signs 21 0xb241b42142304296b172b432432164304210b263b37240314321b263b3724391b263b372916261326032)) = box12112_21_gram758_run0 := by decide +kernel

private theorem box12112_21_gram758_run : box12112_21_gram756_right.bind (run row12112Orientation.signs 21 0xb241b42142304296b172b432432164304210b263b37240314321b263b3724391b263b372916261326032) = box12112_21_gram758_run0 :=
  box12112_21_gram758_run0_eq

def box12112_21_gram758 : Tree 12 := .close 21 0xb241b42142304296b172b432432164304210b263b37240314321b263b3724391b263b372916261326032
private theorem box12112_21_gram758_checked : box12112_21_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram756_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram758_run (by decide +kernel)

def box12112_21_gram756 : Tree 12 := .split 15 0xb263b372b263b37242104031b263439172839362b1629162613292712130 3 6 (77331724767431) box12112_21_gram757 box12112_21_gram758
private theorem box12112_21_gram756_checked : box12112_21_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram755_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram756_run box12112_21_gram756_left_eq box12112_21_gram756_right_eq box12112_21_gram757_checked box12112_21_gram758_checked

private def box12112_21_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram755_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram759_run0 : Option (Grid 12) := box12112_21_gram759_run0Rows.map Grid.ofRows
private theorem box12112_21_gram759_run0_eq : (box12112_21_gram755_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram759_run0 := by decide +kernel

private theorem box12112_21_gram759_run : box12112_21_gram755_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram759_run0 :=
  box12112_21_gram759_run0_eq

def box12112_21_gram759 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram759_checked : box12112_21_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram755_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram759_run (by decide +kernel)

def box12112_21_gram755 : Tree 12 := .split 1 0x7285 2 3 (91794181762211) box12112_21_gram756 box12112_21_gram759
private theorem box12112_21_gram755_checked : box12112_21_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram753_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram755_run box12112_21_gram755_left_eq box12112_21_gram755_right_eq box12112_21_gram756_checked box12112_21_gram759_checked

def box12112_21_gram753 : Tree 12 := .split 6 0x752151325120506365326032 2 8 (-133964077045806) box12112_21_gram754 box12112_21_gram755
private theorem box12112_21_gram753_checked : box12112_21_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram752_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram753_run box12112_21_gram753_left_eq box12112_21_gram753_right_eq box12112_21_gram754_checked box12112_21_gram755_checked

private def box12112_21_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram752_right.bind (run row12112Orientation.signs 8 0x7563b12051207683b063506365326032))).map Grid.toRows)
private def box12112_21_gram760_run0 : Option (Grid 12) := box12112_21_gram760_run0Rows.map Grid.ofRows
private theorem box12112_21_gram760_run0_eq : (box12112_21_gram752_right.bind (run row12112Orientation.signs 8 0x7563b12051207683b063506365326032)) = box12112_21_gram760_run0 := by decide +kernel

private theorem box12112_21_gram760_run : box12112_21_gram752_right.bind (run row12112Orientation.signs 8 0x7563b12051207683b063506365326032) = box12112_21_gram760_run0 :=
  box12112_21_gram760_run0_eq

private def box12112_21_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram760_run0 0 0 2 8 (-133964077045806) false).map Grid.toRows)
private def box12112_21_gram760_left : Option (Grid 12) := box12112_21_gram760_leftRows.map Grid.ofRows
private theorem box12112_21_gram760_left_eq : splitChild? row12112Orientation.signs box12112_21_gram760_run0 0 0 2 8 (-133964077045806) false = box12112_21_gram760_left := by decide +kernel

private def box12112_21_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram760_run0 0 0 2 8 (-133964077045806) true).map Grid.toRows)
private def box12112_21_gram760_right : Option (Grid 12) := box12112_21_gram760_rightRows.map Grid.ofRows
private theorem box12112_21_gram760_right_eq : splitChild? row12112Orientation.signs box12112_21_gram760_run0 0 0 2 8 (-133964077045806) true = box12112_21_gram760_right := by decide +kernel

private def box12112_21_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram760_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram761_run0 : Option (Grid 12) := box12112_21_gram761_run0Rows.map Grid.ofRows
private theorem box12112_21_gram761_run0_eq : (box12112_21_gram760_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram761_run0 := by decide +kernel

private theorem box12112_21_gram761_run : box12112_21_gram760_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram761_run0 :=
  box12112_21_gram761_run0_eq

def box12112_21_gram761 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram761_checked : box12112_21_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram760_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram761_run (by decide +kernel)

private def box12112_21_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram760_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_21_gram762_run0 : Option (Grid 12) := box12112_21_gram762_run0Rows.map Grid.ofRows
private theorem box12112_21_gram762_run0_eq : (box12112_21_gram760_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_21_gram762_run0 := by decide +kernel

private theorem box12112_21_gram762_run : box12112_21_gram760_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_21_gram762_run0 :=
  box12112_21_gram762_run0_eq

private def box12112_21_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram762_run0 0 0 2 3 (91794181762211) false).map Grid.toRows)
private def box12112_21_gram762_left : Option (Grid 12) := box12112_21_gram762_leftRows.map Grid.ofRows
private theorem box12112_21_gram762_left_eq : splitChild? row12112Orientation.signs box12112_21_gram762_run0 0 0 2 3 (91794181762211) false = box12112_21_gram762_left := by decide +kernel

private def box12112_21_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram762_run0 0 0 2 3 (91794181762211) true).map Grid.toRows)
private def box12112_21_gram762_right : Option (Grid 12) := box12112_21_gram762_rightRows.map Grid.ofRows
private theorem box12112_21_gram762_right_eq : splitChild? row12112Orientation.signs box12112_21_gram762_run0 0 0 2 3 (91794181762211) true = box12112_21_gram762_right := by decide +kernel

private def box12112_21_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram762_left.bind (run row12112Orientation.signs 32 0xb172b142b432b1324251b241b4214321423054ba4296b563b372b172b43264514031432154ba4296b563b263b362b432432164304230b263b372403143214210b263b372403143217285b263b372b362439175214210728572837563b26393629162653261325132603292712130))).map Grid.toRows)
private def box12112_21_gram763_run0 : Option (Grid 12) := box12112_21_gram763_run0Rows.map Grid.ofRows
private theorem box12112_21_gram763_run0_eq : (box12112_21_gram762_left.bind (run row12112Orientation.signs 32 0xb172b142b432b1324251b241b4214321423054ba4296b563b372b172b43264514031432154ba4296b563b263b362b432432164304230b263b372403143214210b263b372403143217285b263b372b362439175214210728572837563b26393629162653261325132603292712130)) = box12112_21_gram763_run0 := by decide +kernel

private def box12112_21_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram763_run0.bind (run row12112Orientation.signs 23 0xb172b142b432b1324251b241b4214321423054ba4296b563b372b172b43264514031432154ba4296b563b263b362))).map Grid.toRows)
private def box12112_21_gram763_run32 : Option (Grid 12) := box12112_21_gram763_run32Rows.map Grid.ofRows
private theorem box12112_21_gram763_run32_eq : (box12112_21_gram763_run0.bind (run row12112Orientation.signs 23 0xb172b142b432b1324251b241b4214321423054ba4296b563b372b172b43264514031432154ba4296b563b263b362)) = box12112_21_gram763_run32 := by decide +kernel

private theorem box12112_21_gram763_run : box12112_21_gram762_left.bind (run row12112Orientation.signs 55 0xb172b142b432b1324251b241b4214321423054ba4296b563b372b172b43264514031432154ba4296b563b263b362b432432164304230b263b372403143214210b263b372403143217285b263b372b362439175214210728572837563b26393629162653261325132603292712130) = box12112_21_gram763_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb172b142b432b1324251b241b4214321423054ba4296b563b372b172b43264514031432154ba4296b563b263b362b432432164304230b263b372403143214210b263b372403143217285b263b372b362439175214210728572837563b26393629162653261325132603292712130 box12112_21_gram763_run0_eq (box12112_21_gram763_run32_eq)

def box12112_21_gram763 : Tree 12 := .close 55 0xb172b142b432b1324251b241b4214321423054ba4296b563b372b172b43264514031432154ba4296b563b263b362b432432164304230b263b372403143214210b263b372403143217285b263b372b362439175214210728572837563b26393629162653261325132603292712130
private theorem box12112_21_gram763_checked : box12112_21_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram762_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram763_run (by decide +kernel)

private def box12112_21_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram762_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram764_run0 : Option (Grid 12) := box12112_21_gram764_run0Rows.map Grid.ofRows
private theorem box12112_21_gram764_run0_eq : (box12112_21_gram762_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram764_run0 := by decide +kernel

private theorem box12112_21_gram764_run : box12112_21_gram762_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram764_run0 :=
  box12112_21_gram764_run0_eq

def box12112_21_gram764 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram764_checked : box12112_21_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram762_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram764_run (by decide +kernel)

def box12112_21_gram762 : Tree 12 := .split 1 0x7285 2 3 (91794181762211) box12112_21_gram763 box12112_21_gram764
private theorem box12112_21_gram762_checked : box12112_21_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram760_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram762_run box12112_21_gram762_left_eq box12112_21_gram762_right_eq box12112_21_gram763_checked box12112_21_gram764_checked

def box12112_21_gram760 : Tree 12 := .split 8 0x7563b12051207683b063506365326032 2 8 (-133964077045806) box12112_21_gram761 box12112_21_gram762
private theorem box12112_21_gram760_checked : box12112_21_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram752_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram760_run box12112_21_gram760_left_eq box12112_21_gram760_right_eq box12112_21_gram761_checked box12112_21_gram762_checked

def box12112_21_gram752 : Tree 12 := .split 0 0x0 3 6 (89197175071735) box12112_21_gram753 box12112_21_gram760
private theorem box12112_21_gram752_checked : box12112_21_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram738_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram752_run box12112_21_gram752_left_eq box12112_21_gram752_right_eq box12112_21_gram753_checked box12112_21_gram760_checked

def box12112_21_gram738 : Tree 12 := .split 13 0x9172213032107283213061203210425365826032823172302130 3 6 (65466274463128) box12112_21_gram739 box12112_21_gram752
theorem box12112_21_gram738_checked : box12112_21_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram542_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram738_run box12112_21_gram738_left_eq box12112_21_gram738_right_eq box12112_21_gram739_checked box12112_21_gram752_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
