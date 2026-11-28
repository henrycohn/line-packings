module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram508_right.bind (run row12112Orientation.signs 12 0x213032107283613021303210425365826032823172302130))).map Grid.toRows)
private def box12112_19_gram688_run0 : Option (Grid 12) := box12112_19_gram688_run0Rows.map Grid.ofRows
private theorem box12112_19_gram688_run0_eq : (box12112_19_gram508_right.bind (run row12112Orientation.signs 12 0x213032107283613021303210425365826032823172302130)) = box12112_19_gram688_run0 := by decide +kernel

private theorem box12112_19_gram688_run : box12112_19_gram508_right.bind (run row12112Orientation.signs 12 0x213032107283613021303210425365826032823172302130) = box12112_19_gram688_run0 :=
  box12112_19_gram688_run0_eq

private def box12112_19_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram688_run0 0 0 3 6 (64748768660007) false).map Grid.toRows)
private def box12112_19_gram688_left : Option (Grid 12) := box12112_19_gram688_leftRows.map Grid.ofRows
private theorem box12112_19_gram688_left_eq : splitChild? row12112Orientation.signs box12112_19_gram688_run0 0 0 3 6 (64748768660007) false = box12112_19_gram688_left := by decide +kernel

private def box12112_19_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram688_run0 0 0 3 6 (64748768660007) true).map Grid.toRows)
private def box12112_19_gram688_right : Option (Grid 12) := box12112_19_gram688_rightRows.map Grid.ofRows
private theorem box12112_19_gram688_right_eq : splitChild? row12112Orientation.signs box12112_19_gram688_run0 0 0 3 6 (64748768660007) true = box12112_19_gram688_right := by decide +kernel

private theorem box12112_19_gram689_run : box12112_19_gram688_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram688_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram688_left

private def box12112_19_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram688_left 0 0 3 6 (40959856402035) false).map Grid.toRows)
private def box12112_19_gram689_left : Option (Grid 12) := box12112_19_gram689_leftRows.map Grid.ofRows
private theorem box12112_19_gram689_left_eq : splitChild? row12112Orientation.signs box12112_19_gram688_left 0 0 3 6 (40959856402035) false = box12112_19_gram689_left := by decide +kernel

private def box12112_19_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram688_left 0 0 3 6 (40959856402035) true).map Grid.toRows)
private def box12112_19_gram689_right : Option (Grid 12) := box12112_19_gram689_rightRows.map Grid.ofRows
private theorem box12112_19_gram689_right_eq : splitChild? row12112Orientation.signs box12112_19_gram688_left 0 0 3 6 (40959856402035) true = box12112_19_gram689_right := by decide +kernel

private def box12112_19_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram689_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_19_gram690_run0 : Option (Grid 12) := box12112_19_gram690_run0Rows.map Grid.ofRows
private theorem box12112_19_gram690_run0_eq : (box12112_19_gram689_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_19_gram690_run0 := by decide +kernel

private theorem box12112_19_gram690_run : box12112_19_gram689_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_19_gram690_run0 :=
  box12112_19_gram690_run0_eq

private def box12112_19_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram690_run0 0 0 2 8 (-133759200926419) false).map Grid.toRows)
private def box12112_19_gram690_left : Option (Grid 12) := box12112_19_gram690_leftRows.map Grid.ofRows
private theorem box12112_19_gram690_left_eq : splitChild? row12112Orientation.signs box12112_19_gram690_run0 0 0 2 8 (-133759200926419) false = box12112_19_gram690_left := by decide +kernel

private def box12112_19_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram690_run0 0 0 2 8 (-133759200926419) true).map Grid.toRows)
private def box12112_19_gram690_right : Option (Grid 12) := box12112_19_gram690_rightRows.map Grid.ofRows
private theorem box12112_19_gram690_right_eq : splitChild? row12112Orientation.signs box12112_19_gram690_run0 0 0 2 8 (-133759200926419) true = box12112_19_gram690_right := by decide +kernel

private def box12112_19_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram690_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram691_run0 : Option (Grid 12) := box12112_19_gram691_run0Rows.map Grid.ofRows
private theorem box12112_19_gram691_run0_eq : (box12112_19_gram690_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram691_run0 := by decide +kernel

private theorem box12112_19_gram691_run : box12112_19_gram690_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram691_run0 :=
  box12112_19_gram691_run0_eq

def box12112_19_gram691 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram691_checked : box12112_19_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram690_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram691_run (by decide +kernel)

private def box12112_19_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram690_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_19_gram692_run0 : Option (Grid 12) := box12112_19_gram692_run0Rows.map Grid.ofRows
private theorem box12112_19_gram692_run0_eq : (box12112_19_gram690_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_19_gram692_run0 := by decide +kernel

private theorem box12112_19_gram692_run : box12112_19_gram690_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_19_gram692_run0 :=
  box12112_19_gram692_run0_eq

private def box12112_19_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram692_run0 0 0 2 3 (91298023250393) false).map Grid.toRows)
private def box12112_19_gram692_left : Option (Grid 12) := box12112_19_gram692_leftRows.map Grid.ofRows
private theorem box12112_19_gram692_left_eq : splitChild? row12112Orientation.signs box12112_19_gram692_run0 0 0 2 3 (91298023250393) false = box12112_19_gram692_left := by decide +kernel

private def box12112_19_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram692_run0 0 0 2 3 (91298023250393) true).map Grid.toRows)
private def box12112_19_gram692_right : Option (Grid 12) := box12112_19_gram692_rightRows.map Grid.ofRows
private theorem box12112_19_gram692_right_eq : splitChild? row12112Orientation.signs box12112_19_gram692_run0 0 0 2 3 (91298023250393) true = box12112_19_gram692_right := by decide +kernel

private def box12112_19_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram692_left.bind (run row12112Orientation.signs 17 0x61946430403143214210439140319382439192717283918393628132613292712130))).map Grid.toRows)
private def box12112_19_gram693_run0 : Option (Grid 12) := box12112_19_gram693_run0Rows.map Grid.ofRows
private theorem box12112_19_gram693_run0_eq : (box12112_19_gram692_left.bind (run row12112Orientation.signs 17 0x61946430403143214210439140319382439192717283918393628132613292712130)) = box12112_19_gram693_run0 := by decide +kernel

private theorem box12112_19_gram693_run : box12112_19_gram692_left.bind (run row12112Orientation.signs 17 0x61946430403143214210439140319382439192717283918393628132613292712130) = box12112_19_gram693_run0 :=
  box12112_19_gram693_run0_eq

def box12112_19_gram693 : Tree 12 := .close 17 0x61946430403143214210439140319382439192717283918393628132613292712130
private theorem box12112_19_gram693_checked : box12112_19_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram692_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram693_run (by decide +kernel)

private def box12112_19_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram692_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram694_run0 : Option (Grid 12) := box12112_19_gram694_run0Rows.map Grid.ofRows
private theorem box12112_19_gram694_run0_eq : (box12112_19_gram692_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram694_run0 := by decide +kernel

private theorem box12112_19_gram694_run : box12112_19_gram692_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram694_run0 :=
  box12112_19_gram694_run0_eq

def box12112_19_gram694 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram694_checked : box12112_19_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram692_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram694_run (by decide +kernel)

def box12112_19_gram692 : Tree 12 := .split 1 0x7285 2 3 (91298023250393) box12112_19_gram693 box12112_19_gram694
private theorem box12112_19_gram692_checked : box12112_19_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram690_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram692_run box12112_19_gram692_left_eq box12112_19_gram692_right_eq box12112_19_gram693_checked box12112_19_gram694_checked

def box12112_19_gram690 : Tree 12 := .split 6 0x752151325120506365326032 2 8 (-133759200926419) box12112_19_gram691 box12112_19_gram692
private theorem box12112_19_gram690_checked : box12112_19_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram689_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram690_run box12112_19_gram690_left_eq box12112_19_gram690_right_eq box12112_19_gram691_checked box12112_19_gram692_checked

private def box12112_19_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram689_right.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_19_gram695_run0 : Option (Grid 12) := box12112_19_gram695_run0Rows.map Grid.ofRows
private theorem box12112_19_gram695_run0_eq : (box12112_19_gram689_right.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_19_gram695_run0 := by decide +kernel

private theorem box12112_19_gram695_run : box12112_19_gram689_right.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_19_gram695_run0 :=
  box12112_19_gram695_run0_eq

private def box12112_19_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram695_run0 0 0 2 8 (-133759200926419) false).map Grid.toRows)
private def box12112_19_gram695_left : Option (Grid 12) := box12112_19_gram695_leftRows.map Grid.ofRows
private theorem box12112_19_gram695_left_eq : splitChild? row12112Orientation.signs box12112_19_gram695_run0 0 0 2 8 (-133759200926419) false = box12112_19_gram695_left := by decide +kernel

private def box12112_19_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram695_run0 0 0 2 8 (-133759200926419) true).map Grid.toRows)
private def box12112_19_gram695_right : Option (Grid 12) := box12112_19_gram695_rightRows.map Grid.ofRows
private theorem box12112_19_gram695_right_eq : splitChild? row12112Orientation.signs box12112_19_gram695_run0 0 0 2 8 (-133759200926419) true = box12112_19_gram695_right := by decide +kernel

private def box12112_19_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram695_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram696_run0 : Option (Grid 12) := box12112_19_gram696_run0Rows.map Grid.ofRows
private theorem box12112_19_gram696_run0_eq : (box12112_19_gram695_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram696_run0 := by decide +kernel

private theorem box12112_19_gram696_run : box12112_19_gram695_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram696_run0 :=
  box12112_19_gram696_run0_eq

def box12112_19_gram696 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram696_checked : box12112_19_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram695_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram696_run (by decide +kernel)

private def box12112_19_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram695_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_19_gram697_run0 : Option (Grid 12) := box12112_19_gram697_run0Rows.map Grid.ofRows
private theorem box12112_19_gram697_run0_eq : (box12112_19_gram695_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_19_gram697_run0 := by decide +kernel

private theorem box12112_19_gram697_run : box12112_19_gram695_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_19_gram697_run0 :=
  box12112_19_gram697_run0_eq

private def box12112_19_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram697_run0 0 0 2 3 (91298023250393) false).map Grid.toRows)
private def box12112_19_gram697_left : Option (Grid 12) := box12112_19_gram697_leftRows.map Grid.ofRows
private theorem box12112_19_gram697_left_eq : splitChild? row12112Orientation.signs box12112_19_gram697_run0 0 0 2 3 (91298023250393) false = box12112_19_gram697_left := by decide +kernel

private def box12112_19_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram697_run0 0 0 2 3 (91298023250393) true).map Grid.toRows)
private def box12112_19_gram697_right : Option (Grid 12) := box12112_19_gram697_rightRows.map Grid.ofRows
private theorem box12112_19_gram697_right_eq : splitChild? row12112Orientation.signs box12112_19_gram697_run0 0 0 2 3 (91298023250393) true = box12112_19_gram697_right := by decide +kernel

private def box12112_19_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram697_left.bind (run row12112Orientation.signs 18 0xb263b3724210b263b3724031b263b372439172839183b2639362b1628132613292712130))).map Grid.toRows)
private def box12112_19_gram698_run0 : Option (Grid 12) := box12112_19_gram698_run0Rows.map Grid.ofRows
private theorem box12112_19_gram698_run0_eq : (box12112_19_gram697_left.bind (run row12112Orientation.signs 18 0xb263b3724210b263b3724031b263b372439172839183b2639362b1628132613292712130)) = box12112_19_gram698_run0 := by decide +kernel

private theorem box12112_19_gram698_run : box12112_19_gram697_left.bind (run row12112Orientation.signs 18 0xb263b3724210b263b3724031b263b372439172839183b2639362b1628132613292712130) = box12112_19_gram698_run0 :=
  box12112_19_gram698_run0_eq

private def box12112_19_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram698_run0 0 0 3 6 (52854312531021) false).map Grid.toRows)
private def box12112_19_gram698_left : Option (Grid 12) := box12112_19_gram698_leftRows.map Grid.ofRows
private theorem box12112_19_gram698_left_eq : splitChild? row12112Orientation.signs box12112_19_gram698_run0 0 0 3 6 (52854312531021) false = box12112_19_gram698_left := by decide +kernel

private def box12112_19_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram698_run0 0 0 3 6 (52854312531021) true).map Grid.toRows)
private def box12112_19_gram698_right : Option (Grid 12) := box12112_19_gram698_rightRows.map Grid.ofRows
private theorem box12112_19_gram698_right_eq : splitChild? row12112Orientation.signs box12112_19_gram698_run0 0 0 3 6 (52854312531021) true = box12112_19_gram698_right := by decide +kernel

private def box12112_19_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram698_left.bind (run row12112Orientation.signs 9 0x619464304031432143919183936261326032))).map Grid.toRows)
private def box12112_19_gram699_run0 : Option (Grid 12) := box12112_19_gram699_run0Rows.map Grid.ofRows
private theorem box12112_19_gram699_run0_eq : (box12112_19_gram698_left.bind (run row12112Orientation.signs 9 0x619464304031432143919183936261326032)) = box12112_19_gram699_run0 := by decide +kernel

private theorem box12112_19_gram699_run : box12112_19_gram698_left.bind (run row12112Orientation.signs 9 0x619464304031432143919183936261326032) = box12112_19_gram699_run0 :=
  box12112_19_gram699_run0_eq

def box12112_19_gram699 : Tree 12 := .close 9 0x619464304031432143919183936261326032
private theorem box12112_19_gram699_checked : box12112_19_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram698_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram699_run (by decide +kernel)

private def box12112_19_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram698_right.bind (run row12112Orientation.signs 22 0xb241b4214296b263b372b172b4324321643042304210b263b37240314321b263b3724391b263b37293626032))).map Grid.toRows)
private def box12112_19_gram700_run0 : Option (Grid 12) := box12112_19_gram700_run0Rows.map Grid.ofRows
private theorem box12112_19_gram700_run0_eq : (box12112_19_gram698_right.bind (run row12112Orientation.signs 22 0xb241b4214296b263b372b172b4324321643042304210b263b37240314321b263b3724391b263b37293626032)) = box12112_19_gram700_run0 := by decide +kernel

private theorem box12112_19_gram700_run : box12112_19_gram698_right.bind (run row12112Orientation.signs 22 0xb241b4214296b263b372b172b4324321643042304210b263b37240314321b263b3724391b263b37293626032) = box12112_19_gram700_run0 :=
  box12112_19_gram700_run0_eq

def box12112_19_gram700 : Tree 12 := .close 22 0xb241b4214296b263b372b172b4324321643042304210b263b37240314321b263b3724391b263b37293626032
private theorem box12112_19_gram700_checked : box12112_19_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram698_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram700_run (by decide +kernel)

def box12112_19_gram698 : Tree 12 := .split 18 0xb263b3724210b263b3724031b263b372439172839183b2639362b1628132613292712130 3 6 (52854312531021) box12112_19_gram699 box12112_19_gram700
private theorem box12112_19_gram698_checked : box12112_19_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram697_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram698_run box12112_19_gram698_left_eq box12112_19_gram698_right_eq box12112_19_gram699_checked box12112_19_gram700_checked

private def box12112_19_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram697_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram701_run0 : Option (Grid 12) := box12112_19_gram701_run0Rows.map Grid.ofRows
private theorem box12112_19_gram701_run0_eq : (box12112_19_gram697_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram701_run0 := by decide +kernel

private theorem box12112_19_gram701_run : box12112_19_gram697_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram701_run0 :=
  box12112_19_gram701_run0_eq

def box12112_19_gram701 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram701_checked : box12112_19_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram697_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram701_run (by decide +kernel)

def box12112_19_gram697 : Tree 12 := .split 1 0x7285 2 3 (91298023250393) box12112_19_gram698 box12112_19_gram701
private theorem box12112_19_gram697_checked : box12112_19_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram695_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram697_run box12112_19_gram697_left_eq box12112_19_gram697_right_eq box12112_19_gram698_checked box12112_19_gram701_checked

def box12112_19_gram695 : Tree 12 := .split 6 0x752151325120506365326032 2 8 (-133759200926419) box12112_19_gram696 box12112_19_gram697
private theorem box12112_19_gram695_checked : box12112_19_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram689_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram695_run box12112_19_gram695_left_eq box12112_19_gram695_right_eq box12112_19_gram696_checked box12112_19_gram697_checked

def box12112_19_gram689 : Tree 12 := .split 0 0x0 3 6 (40959856402035) box12112_19_gram690 box12112_19_gram695
private theorem box12112_19_gram689_checked : box12112_19_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram688_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram689_run box12112_19_gram689_left_eq box12112_19_gram689_right_eq box12112_19_gram690_checked box12112_19_gram695_checked

private theorem box12112_19_gram702_run : box12112_19_gram688_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram688_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram688_right

private def box12112_19_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram688_right 0 0 3 6 (88537680917979) false).map Grid.toRows)
private def box12112_19_gram702_left : Option (Grid 12) := box12112_19_gram702_leftRows.map Grid.ofRows
private theorem box12112_19_gram702_left_eq : splitChild? row12112Orientation.signs box12112_19_gram688_right 0 0 3 6 (88537680917979) false = box12112_19_gram702_left := by decide +kernel

private def box12112_19_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram688_right 0 0 3 6 (88537680917979) true).map Grid.toRows)
private def box12112_19_gram702_right : Option (Grid 12) := box12112_19_gram702_rightRows.map Grid.ofRows
private theorem box12112_19_gram702_right_eq : splitChild? row12112Orientation.signs box12112_19_gram688_right 0 0 3 6 (88537680917979) true = box12112_19_gram702_right := by decide +kernel

private def box12112_19_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram702_left.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032))).map Grid.toRows)
private def box12112_19_gram703_run0 : Option (Grid 12) := box12112_19_gram703_run0Rows.map Grid.ofRows
private theorem box12112_19_gram703_run0_eq : (box12112_19_gram702_left.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032)) = box12112_19_gram703_run0 := by decide +kernel

private theorem box12112_19_gram703_run : box12112_19_gram702_left.bind (run row12112Orientation.signs 8 0x75217285752151325120506365326032) = box12112_19_gram703_run0 :=
  box12112_19_gram703_run0_eq

private def box12112_19_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram703_run0 0 0 2 8 (-133759200926419) false).map Grid.toRows)
private def box12112_19_gram703_left : Option (Grid 12) := box12112_19_gram703_leftRows.map Grid.ofRows
private theorem box12112_19_gram703_left_eq : splitChild? row12112Orientation.signs box12112_19_gram703_run0 0 0 2 8 (-133759200926419) false = box12112_19_gram703_left := by decide +kernel

private def box12112_19_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram703_run0 0 0 2 8 (-133759200926419) true).map Grid.toRows)
private def box12112_19_gram703_right : Option (Grid 12) := box12112_19_gram703_rightRows.map Grid.ofRows
private theorem box12112_19_gram703_right_eq : splitChild? row12112Orientation.signs box12112_19_gram703_run0 0 0 2 8 (-133759200926419) true = box12112_19_gram703_right := by decide +kernel

private def box12112_19_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram703_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram704_run0 : Option (Grid 12) := box12112_19_gram704_run0Rows.map Grid.ofRows
private theorem box12112_19_gram704_run0_eq : (box12112_19_gram703_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram704_run0 := by decide +kernel

private theorem box12112_19_gram704_run : box12112_19_gram703_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram704_run0 :=
  box12112_19_gram704_run0_eq

def box12112_19_gram704 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram704_checked : box12112_19_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram703_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram704_run (by decide +kernel)

private def box12112_19_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram703_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_19_gram705_run0 : Option (Grid 12) := box12112_19_gram705_run0Rows.map Grid.ofRows
private theorem box12112_19_gram705_run0_eq : (box12112_19_gram703_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_19_gram705_run0 := by decide +kernel

private theorem box12112_19_gram705_run : box12112_19_gram703_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_19_gram705_run0 :=
  box12112_19_gram705_run0_eq

private def box12112_19_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram705_run0 0 0 2 3 (91298023250393) false).map Grid.toRows)
private def box12112_19_gram705_left : Option (Grid 12) := box12112_19_gram705_leftRows.map Grid.ofRows
private theorem box12112_19_gram705_left_eq : splitChild? row12112Orientation.signs box12112_19_gram705_run0 0 0 2 3 (91298023250393) false = box12112_19_gram705_left := by decide +kernel

private def box12112_19_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram705_run0 0 0 2 3 (91298023250393) true).map Grid.toRows)
private def box12112_19_gram705_right : Option (Grid 12) := box12112_19_gram705_rightRows.map Grid.ofRows
private theorem box12112_19_gram705_right_eq : splitChild? row12112Orientation.signs box12112_19_gram705_run0 0 0 2 3 (91298023250393) true = box12112_19_gram705_right := by decide +kernel

private def box12112_19_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram705_left.bind (run row12112Orientation.signs 32 0x42b772b442b3b2634263b372b342b4327421432142304296b263b37240314321643042304210b263b3727431403143214210b263b37243914031b263b3729362439192717283b263936291626132603292712130))).map Grid.toRows)
private def box12112_19_gram706_run0 : Option (Grid 12) := box12112_19_gram706_run0Rows.map Grid.ofRows
private theorem box12112_19_gram706_run0_eq : (box12112_19_gram705_left.bind (run row12112Orientation.signs 32 0x42b772b442b3b2634263b372b342b4327421432142304296b263b37240314321643042304210b263b3727431403143214210b263b37243914031b263b3729362439192717283b263936291626132603292712130)) = box12112_19_gram706_run0 := by decide +kernel

private def box12112_19_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram706_run0.bind (run row12112Orientation.signs 10 0x42b772b442b3b2634263b372b342b43274214321))).map Grid.toRows)
private def box12112_19_gram706_run32 : Option (Grid 12) := box12112_19_gram706_run32Rows.map Grid.ofRows
private theorem box12112_19_gram706_run32_eq : (box12112_19_gram706_run0.bind (run row12112Orientation.signs 10 0x42b772b442b3b2634263b372b342b43274214321)) = box12112_19_gram706_run32 := by decide +kernel

private theorem box12112_19_gram706_run : box12112_19_gram705_left.bind (run row12112Orientation.signs 42 0x42b772b442b3b2634263b372b342b4327421432142304296b263b37240314321643042304210b263b3727431403143214210b263b37243914031b263b3729362439192717283b263936291626132603292712130) = box12112_19_gram706_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x42b772b442b3b2634263b372b342b4327421432142304296b263b37240314321643042304210b263b3727431403143214210b263b37243914031b263b3729362439192717283b263936291626132603292712130 box12112_19_gram706_run0_eq (box12112_19_gram706_run32_eq)

def box12112_19_gram706 : Tree 12 := .close 42 0x42b772b442b3b2634263b372b342b4327421432142304296b263b37240314321643042304210b263b3727431403143214210b263b37243914031b263b3729362439192717283b263936291626132603292712130
private theorem box12112_19_gram706_checked : box12112_19_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram705_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram706_run (by decide +kernel)

private def box12112_19_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram705_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram707_run0 : Option (Grid 12) := box12112_19_gram707_run0Rows.map Grid.ofRows
private theorem box12112_19_gram707_run0_eq : (box12112_19_gram705_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram707_run0 := by decide +kernel

private theorem box12112_19_gram707_run : box12112_19_gram705_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram707_run0 :=
  box12112_19_gram707_run0_eq

def box12112_19_gram707 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram707_checked : box12112_19_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram705_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram707_run (by decide +kernel)

def box12112_19_gram705 : Tree 12 := .split 2 0x91727285 2 3 (91298023250393) box12112_19_gram706 box12112_19_gram707
private theorem box12112_19_gram705_checked : box12112_19_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram703_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram705_run box12112_19_gram705_left_eq box12112_19_gram705_right_eq box12112_19_gram706_checked box12112_19_gram707_checked

def box12112_19_gram703 : Tree 12 := .split 8 0x75217285752151325120506365326032 2 8 (-133759200926419) box12112_19_gram704 box12112_19_gram705
private theorem box12112_19_gram703_checked : box12112_19_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram702_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram703_run box12112_19_gram703_left_eq box12112_19_gram703_right_eq box12112_19_gram704_checked box12112_19_gram705_checked

private def box12112_19_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram702_right.bind (run row12112Orientation.signs 10 0x7521b1207285b063752151325120506365326032))).map Grid.toRows)
private def box12112_19_gram708_run0 : Option (Grid 12) := box12112_19_gram708_run0Rows.map Grid.ofRows
private theorem box12112_19_gram708_run0_eq : (box12112_19_gram702_right.bind (run row12112Orientation.signs 10 0x7521b1207285b063752151325120506365326032)) = box12112_19_gram708_run0 := by decide +kernel

private theorem box12112_19_gram708_run : box12112_19_gram702_right.bind (run row12112Orientation.signs 10 0x7521b1207285b063752151325120506365326032) = box12112_19_gram708_run0 :=
  box12112_19_gram708_run0_eq

private def box12112_19_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram708_run0 0 0 2 8 (-133759200926419) false).map Grid.toRows)
private def box12112_19_gram708_left : Option (Grid 12) := box12112_19_gram708_leftRows.map Grid.ofRows
private theorem box12112_19_gram708_left_eq : splitChild? row12112Orientation.signs box12112_19_gram708_run0 0 0 2 8 (-133759200926419) false = box12112_19_gram708_left := by decide +kernel

private def box12112_19_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram708_run0 0 0 2 8 (-133759200926419) true).map Grid.toRows)
private def box12112_19_gram708_right : Option (Grid 12) := box12112_19_gram708_rightRows.map Grid.ofRows
private theorem box12112_19_gram708_right_eq : splitChild? row12112Orientation.signs box12112_19_gram708_run0 0 0 2 8 (-133759200926419) true = box12112_19_gram708_right := by decide +kernel

private def box12112_19_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram708_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram709_run0 : Option (Grid 12) := box12112_19_gram709_run0Rows.map Grid.ofRows
private theorem box12112_19_gram709_run0_eq : (box12112_19_gram708_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram709_run0 := by decide +kernel

private theorem box12112_19_gram709_run : box12112_19_gram708_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram709_run0 :=
  box12112_19_gram709_run0_eq

def box12112_19_gram709 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram709_checked : box12112_19_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram708_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram709_run (by decide +kernel)

private def box12112_19_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram708_right.bind (run row12112Orientation.signs 4 0xb263b3877285b863))).map Grid.toRows)
private def box12112_19_gram710_run0 : Option (Grid 12) := box12112_19_gram710_run0Rows.map Grid.ofRows
private theorem box12112_19_gram710_run0_eq : (box12112_19_gram708_right.bind (run row12112Orientation.signs 4 0xb263b3877285b863)) = box12112_19_gram710_run0 := by decide +kernel

private theorem box12112_19_gram710_run : box12112_19_gram708_right.bind (run row12112Orientation.signs 4 0xb263b3877285b863) = box12112_19_gram710_run0 :=
  box12112_19_gram710_run0_eq

private def box12112_19_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram710_run0 0 0 2 3 (91298023250393) false).map Grid.toRows)
private def box12112_19_gram710_left : Option (Grid 12) := box12112_19_gram710_leftRows.map Grid.ofRows
private theorem box12112_19_gram710_left_eq : splitChild? row12112Orientation.signs box12112_19_gram710_run0 0 0 2 3 (91298023250393) false = box12112_19_gram710_left := by decide +kernel

private def box12112_19_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram710_run0 0 0 2 3 (91298023250393) true).map Grid.toRows)
private def box12112_19_gram710_right : Option (Grid 12) := box12112_19_gram710_rightRows.map Grid.ofRows
private theorem box12112_19_gram710_right_eq : splitChild? row12112Orientation.signs box12112_19_gram710_run0 0 0 2 3 (91298023250393) true = box12112_19_gram710_right := by decide +kernel

private def box12112_19_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram710_left.bind (run row12112Orientation.signs 32 0xb241b42142304296b43264514251403154bab563b263b372b172b362b432432142304210b263b372b36240314321b263b372b362439142107283b263b372b3629362916265326132513292712130))).map Grid.toRows)
private def box12112_19_gram711_run0 : Option (Grid 12) := box12112_19_gram711_run0Rows.map Grid.ofRows
private theorem box12112_19_gram711_run0_eq : (box12112_19_gram710_left.bind (run row12112Orientation.signs 32 0xb241b42142304296b43264514251403154bab563b263b372b172b362b432432142304210b263b372b36240314321b263b372b362439142107283b263b372b3629362916265326132513292712130)) = box12112_19_gram711_run0 := by decide +kernel

private def box12112_19_gram711_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram711_run0.bind (run row12112Orientation.signs 7 0xb241b42142304296b43264514251))).map Grid.toRows)
private def box12112_19_gram711_run32 : Option (Grid 12) := box12112_19_gram711_run32Rows.map Grid.ofRows
private theorem box12112_19_gram711_run32_eq : (box12112_19_gram711_run0.bind (run row12112Orientation.signs 7 0xb241b42142304296b43264514251)) = box12112_19_gram711_run32 := by decide +kernel

private theorem box12112_19_gram711_run : box12112_19_gram710_left.bind (run row12112Orientation.signs 39 0xb241b42142304296b43264514251403154bab563b263b372b172b362b432432142304210b263b372b36240314321b263b372b362439142107283b263b372b3629362916265326132513292712130) = box12112_19_gram711_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb241b42142304296b43264514251403154bab563b263b372b172b362b432432142304210b263b372b36240314321b263b372b362439142107283b263b372b3629362916265326132513292712130 box12112_19_gram711_run0_eq (box12112_19_gram711_run32_eq)

def box12112_19_gram711 : Tree 12 := .close 39 0xb241b42142304296b43264514251403154bab563b263b372b172b362b432432142304210b263b372b36240314321b263b372b362439142107283b263b372b3629362916265326132513292712130
private theorem box12112_19_gram711_checked : box12112_19_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram710_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram711_run (by decide +kernel)

private def box12112_19_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram710_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram712_run0 : Option (Grid 12) := box12112_19_gram712_run0Rows.map Grid.ofRows
private theorem box12112_19_gram712_run0_eq : (box12112_19_gram710_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram712_run0 := by decide +kernel

private theorem box12112_19_gram712_run : box12112_19_gram710_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram712_run0 :=
  box12112_19_gram712_run0_eq

def box12112_19_gram712 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram712_checked : box12112_19_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram710_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram712_run (by decide +kernel)

def box12112_19_gram710 : Tree 12 := .split 4 0xb263b3877285b863 2 3 (91298023250393) box12112_19_gram711 box12112_19_gram712
private theorem box12112_19_gram710_checked : box12112_19_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram708_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram710_run box12112_19_gram710_left_eq box12112_19_gram710_right_eq box12112_19_gram711_checked box12112_19_gram712_checked

def box12112_19_gram708 : Tree 12 := .split 10 0x7521b1207285b063752151325120506365326032 2 8 (-133759200926419) box12112_19_gram709 box12112_19_gram710
private theorem box12112_19_gram708_checked : box12112_19_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram702_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram708_run box12112_19_gram708_left_eq box12112_19_gram708_right_eq box12112_19_gram709_checked box12112_19_gram710_checked

def box12112_19_gram702 : Tree 12 := .split 0 0x0 3 6 (88537680917979) box12112_19_gram703 box12112_19_gram708
private theorem box12112_19_gram702_checked : box12112_19_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram688_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram702_run box12112_19_gram702_left_eq box12112_19_gram702_right_eq box12112_19_gram703_checked box12112_19_gram708_checked

def box12112_19_gram688 : Tree 12 := .split 12 0x213032107283613021303210425365826032823172302130 3 6 (64748768660007) box12112_19_gram689 box12112_19_gram702
theorem box12112_19_gram688_checked : box12112_19_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram508_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram688_run box12112_19_gram688_left_eq box12112_19_gram688_right_eq box12112_19_gram689_checked box12112_19_gram702_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
