module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_13_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram374_right.bind (run row12112Orientation.signs 13 0x3210728321303210613021303210425365826032823172302130))).map Grid.toRows)
private def box12112_13_gram494_run0 : Option (Grid 12) := box12112_13_gram494_run0Rows.map Grid.ofRows
private theorem box12112_13_gram494_run0_eq : (box12112_13_gram374_right.bind (run row12112Orientation.signs 13 0x3210728321303210613021303210425365826032823172302130)) = box12112_13_gram494_run0 := by decide +kernel

private theorem box12112_13_gram494_run : box12112_13_gram374_right.bind (run row12112Orientation.signs 13 0x3210728321303210613021303210425365826032823172302130) = box12112_13_gram494_run0 :=
  box12112_13_gram494_run0_eq

private def box12112_13_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram494_run0 0 0 3 6 (62615499902883) false).map Grid.toRows)
private def box12112_13_gram494_left : Option (Grid 12) := box12112_13_gram494_leftRows.map Grid.ofRows
private theorem box12112_13_gram494_left_eq : splitChild? row12112Orientation.signs box12112_13_gram494_run0 0 0 3 6 (62615499902883) false = box12112_13_gram494_left := by decide +kernel

private def box12112_13_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram494_run0 0 0 3 6 (62615499902883) true).map Grid.toRows)
private def box12112_13_gram494_right : Option (Grid 12) := box12112_13_gram494_rightRows.map Grid.ofRows
private theorem box12112_13_gram494_right_eq : splitChild? row12112Orientation.signs box12112_13_gram494_run0 0 0 3 6 (62615499902883) true = box12112_13_gram494_right := by decide +kernel

private def box12112_13_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram494_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032))).map Grid.toRows)
private def box12112_13_gram495_run0 : Option (Grid 12) := box12112_13_gram495_run0Rows.map Grid.ofRows
private theorem box12112_13_gram495_run0_eq : (box12112_13_gram494_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032)) = box12112_13_gram495_run0 := by decide +kernel

private theorem box12112_13_gram495_run : box12112_13_gram494_left.bind (run row12112Orientation.signs 6 0x752151325120506365326032) = box12112_13_gram495_run0 :=
  box12112_13_gram495_run0_eq

private def box12112_13_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram495_run0 0 0 3 6 (38655760805523) false).map Grid.toRows)
private def box12112_13_gram495_left : Option (Grid 12) := box12112_13_gram495_leftRows.map Grid.ofRows
private theorem box12112_13_gram495_left_eq : splitChild? row12112Orientation.signs box12112_13_gram495_run0 0 0 3 6 (38655760805523) false = box12112_13_gram495_left := by decide +kernel

private def box12112_13_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram495_run0 0 0 3 6 (38655760805523) true).map Grid.toRows)
private def box12112_13_gram495_right : Option (Grid 12) := box12112_13_gram495_rightRows.map Grid.ofRows
private theorem box12112_13_gram495_right_eq : splitChild? row12112Orientation.signs box12112_13_gram495_run0 0 0 3 6 (38655760805523) true = box12112_13_gram495_right := by decide +kernel

private def box12112_13_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram495_left.bind (run row12112Orientation.signs 2 0x93629271))).map Grid.toRows)
private def box12112_13_gram496_run0 : Option (Grid 12) := box12112_13_gram496_run0Rows.map Grid.ofRows
private theorem box12112_13_gram496_run0_eq : (box12112_13_gram495_left.bind (run row12112Orientation.signs 2 0x93629271)) = box12112_13_gram496_run0 := by decide +kernel

private theorem box12112_13_gram496_run : box12112_13_gram495_left.bind (run row12112Orientation.signs 2 0x93629271) = box12112_13_gram496_run0 :=
  box12112_13_gram496_run0_eq

private def box12112_13_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram496_run0 0 0 2 8 (-133094883429633) false).map Grid.toRows)
private def box12112_13_gram496_left : Option (Grid 12) := box12112_13_gram496_leftRows.map Grid.ofRows
private theorem box12112_13_gram496_left_eq : splitChild? row12112Orientation.signs box12112_13_gram496_run0 0 0 2 8 (-133094883429633) false = box12112_13_gram496_left := by decide +kernel

private def box12112_13_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram496_run0 0 0 2 8 (-133094883429633) true).map Grid.toRows)
private def box12112_13_gram496_right : Option (Grid 12) := box12112_13_gram496_rightRows.map Grid.ofRows
private theorem box12112_13_gram496_right_eq : splitChild? row12112Orientation.signs box12112_13_gram496_run0 0 0 2 8 (-133094883429633) true = box12112_13_gram496_right := by decide +kernel

private def box12112_13_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram496_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_13_gram497_run0 : Option (Grid 12) := box12112_13_gram497_run0Rows.map Grid.ofRows
private theorem box12112_13_gram497_run0_eq : (box12112_13_gram496_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_13_gram497_run0 := by decide +kernel

private theorem box12112_13_gram497_run : box12112_13_gram496_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_13_gram497_run0 :=
  box12112_13_gram497_run0_eq

def box12112_13_gram497 : Tree 12 := .close 1 0x8032
private theorem box12112_13_gram497_checked : box12112_13_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram496_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram497_run (by decide +kernel)

private def box12112_13_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram496_right.bind (run row12112Orientation.signs 2 0x91838132))).map Grid.toRows)
private def box12112_13_gram498_run0 : Option (Grid 12) := box12112_13_gram498_run0Rows.map Grid.ofRows
private theorem box12112_13_gram498_run0_eq : (box12112_13_gram496_right.bind (run row12112Orientation.signs 2 0x91838132)) = box12112_13_gram498_run0 := by decide +kernel

private theorem box12112_13_gram498_run : box12112_13_gram496_right.bind (run row12112Orientation.signs 2 0x91838132) = box12112_13_gram498_run0 :=
  box12112_13_gram498_run0_eq

private def box12112_13_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram498_run0 0 0 2 3 (89813561425410) false).map Grid.toRows)
private def box12112_13_gram498_left : Option (Grid 12) := box12112_13_gram498_leftRows.map Grid.ofRows
private theorem box12112_13_gram498_left_eq : splitChild? row12112Orientation.signs box12112_13_gram498_run0 0 0 2 3 (89813561425410) false = box12112_13_gram498_left := by decide +kernel

private def box12112_13_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram498_run0 0 0 2 3 (89813561425410) true).map Grid.toRows)
private def box12112_13_gram498_right : Option (Grid 12) := box12112_13_gram498_rightRows.map Grid.ofRows
private theorem box12112_13_gram498_right_eq : splitChild? row12112Orientation.signs box12112_13_gram498_run0 0 0 2 3 (89813561425410) true = box12112_13_gram498_right := by decide +kernel

private def box12112_13_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram498_left.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613292712130))).map Grid.toRows)
private def box12112_13_gram499_run0 : Option (Grid 12) := box12112_13_gram499_run0Rows.map Grid.ofRows
private theorem box12112_13_gram499_run0_eq : (box12112_13_gram498_left.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613292712130)) = box12112_13_gram499_run0 := by decide +kernel

private theorem box12112_13_gram499_run : box12112_13_gram498_left.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132613292712130) = box12112_13_gram499_run0 :=
  box12112_13_gram499_run0_eq

def box12112_13_gram499 : Tree 12 := .close 12 0x619464304031432143914210918393628132613292712130
private theorem box12112_13_gram499_checked : box12112_13_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram498_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram499_run (by decide +kernel)

private def box12112_13_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram498_right.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_13_gram500_run0 : Option (Grid 12) := box12112_13_gram500_run0Rows.map Grid.ofRows
private theorem box12112_13_gram500_run0_eq : (box12112_13_gram498_right.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_13_gram500_run0 := by decide +kernel

private theorem box12112_13_gram500_run : box12112_13_gram498_right.bind (run row12112Orientation.signs 2 0x82968632) = box12112_13_gram500_run0 :=
  box12112_13_gram500_run0_eq

def box12112_13_gram500 : Tree 12 := .close 2 0x82968632
private theorem box12112_13_gram500_checked : box12112_13_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram498_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram500_run (by decide +kernel)

def box12112_13_gram498 : Tree 12 := .split 2 0x91838132 2 3 (89813561425410) box12112_13_gram499 box12112_13_gram500
private theorem box12112_13_gram498_checked : box12112_13_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram496_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram498_run box12112_13_gram498_left_eq box12112_13_gram498_right_eq box12112_13_gram499_checked box12112_13_gram500_checked

def box12112_13_gram496 : Tree 12 := .split 2 0x93629271 2 8 (-133094883429633) box12112_13_gram497 box12112_13_gram498
private theorem box12112_13_gram496_checked : box12112_13_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram495_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram496_run box12112_13_gram496_left_eq box12112_13_gram496_right_eq box12112_13_gram497_checked box12112_13_gram498_checked

private theorem box12112_13_gram501_run : box12112_13_gram495_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram495_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram495_right

private def box12112_13_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram495_right 0 0 2 8 (-133094883429633) false).map Grid.toRows)
private def box12112_13_gram501_left : Option (Grid 12) := box12112_13_gram501_leftRows.map Grid.ofRows
private theorem box12112_13_gram501_left_eq : splitChild? row12112Orientation.signs box12112_13_gram495_right 0 0 2 8 (-133094883429633) false = box12112_13_gram501_left := by decide +kernel

private def box12112_13_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram495_right 0 0 2 8 (-133094883429633) true).map Grid.toRows)
private def box12112_13_gram501_right : Option (Grid 12) := box12112_13_gram501_rightRows.map Grid.ofRows
private theorem box12112_13_gram501_right_eq : splitChild? row12112Orientation.signs box12112_13_gram495_right 0 0 2 8 (-133094883429633) true = box12112_13_gram501_right := by decide +kernel

private def box12112_13_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram501_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_13_gram502_run0 : Option (Grid 12) := box12112_13_gram502_run0Rows.map Grid.ofRows
private theorem box12112_13_gram502_run0_eq : (box12112_13_gram501_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_13_gram502_run0 := by decide +kernel

private theorem box12112_13_gram502_run : box12112_13_gram501_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_13_gram502_run0 :=
  box12112_13_gram502_run0_eq

def box12112_13_gram502 : Tree 12 := .close 1 0x8032
private theorem box12112_13_gram502_checked : box12112_13_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram501_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram502_run (by decide +kernel)

private def box12112_13_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram501_right.bind (run row12112Orientation.signs 4 0x8673917276327285))).map Grid.toRows)
private def box12112_13_gram503_run0 : Option (Grid 12) := box12112_13_gram503_run0Rows.map Grid.ofRows
private theorem box12112_13_gram503_run0_eq : (box12112_13_gram501_right.bind (run row12112Orientation.signs 4 0x8673917276327285)) = box12112_13_gram503_run0 := by decide +kernel

private theorem box12112_13_gram503_run : box12112_13_gram501_right.bind (run row12112Orientation.signs 4 0x8673917276327285) = box12112_13_gram503_run0 :=
  box12112_13_gram503_run0_eq

private def box12112_13_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram503_run0 0 0 2 3 (89813561425410) false).map Grid.toRows)
private def box12112_13_gram503_left : Option (Grid 12) := box12112_13_gram503_leftRows.map Grid.ofRows
private theorem box12112_13_gram503_left_eq : splitChild? row12112Orientation.signs box12112_13_gram503_run0 0 0 2 3 (89813561425410) false = box12112_13_gram503_left := by decide +kernel

private def box12112_13_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram503_run0 0 0 2 3 (89813561425410) true).map Grid.toRows)
private def box12112_13_gram503_right : Option (Grid 12) := box12112_13_gram503_rightRows.map Grid.ofRows
private theorem box12112_13_gram503_right_eq : splitChild? row12112Orientation.signs box12112_13_gram503_run0 0 0 2 3 (89813561425410) true = box12112_13_gram503_right := by decide +kernel

private def box12112_13_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram503_left.bind (run row12112Orientation.signs 14 0x63216194643040314321439142109183936281326132603292712130))).map Grid.toRows)
private def box12112_13_gram504_run0 : Option (Grid 12) := box12112_13_gram504_run0Rows.map Grid.ofRows
private theorem box12112_13_gram504_run0_eq : (box12112_13_gram503_left.bind (run row12112Orientation.signs 14 0x63216194643040314321439142109183936281326132603292712130)) = box12112_13_gram504_run0 := by decide +kernel

private theorem box12112_13_gram504_run : box12112_13_gram503_left.bind (run row12112Orientation.signs 14 0x63216194643040314321439142109183936281326132603292712130) = box12112_13_gram504_run0 :=
  box12112_13_gram504_run0_eq

def box12112_13_gram504 : Tree 12 := .close 14 0x63216194643040314321439142109183936281326132603292712130
private theorem box12112_13_gram504_checked : box12112_13_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram503_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram504_run (by decide +kernel)

private def box12112_13_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram503_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130))).map Grid.toRows)
private def box12112_13_gram505_run0 : Option (Grid 12) := box12112_13_gram505_run0Rows.map Grid.ofRows
private theorem box12112_13_gram505_run0_eq : (box12112_13_gram503_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130)) = box12112_13_gram505_run0 := by decide +kernel

private theorem box12112_13_gram505_run : box12112_13_gram503_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130) = box12112_13_gram505_run0 :=
  box12112_13_gram505_run0_eq

def box12112_13_gram505 : Tree 12 := .close 6 0x803282969286863292712130
private theorem box12112_13_gram505_checked : box12112_13_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram503_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram505_run (by decide +kernel)

def box12112_13_gram503 : Tree 12 := .split 4 0x8673917276327285 2 3 (89813561425410) box12112_13_gram504 box12112_13_gram505
private theorem box12112_13_gram503_checked : box12112_13_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram501_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram503_run box12112_13_gram503_left_eq box12112_13_gram503_right_eq box12112_13_gram504_checked box12112_13_gram505_checked

def box12112_13_gram501 : Tree 12 := .split 0 0x0 2 8 (-133094883429633) box12112_13_gram502 box12112_13_gram503
private theorem box12112_13_gram501_checked : box12112_13_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram495_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram501_run box12112_13_gram501_left_eq box12112_13_gram501_right_eq box12112_13_gram502_checked box12112_13_gram503_checked

def box12112_13_gram495 : Tree 12 := .split 6 0x752151325120506365326032 3 6 (38655760805523) box12112_13_gram496 box12112_13_gram501
private theorem box12112_13_gram495_checked : box12112_13_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram495_run box12112_13_gram495_left_eq box12112_13_gram495_right_eq box12112_13_gram496_checked box12112_13_gram501_checked

private theorem box12112_13_gram506_run : box12112_13_gram494_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram494_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram494_right

private def box12112_13_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram494_right 0 0 3 6 (86575239000243) false).map Grid.toRows)
private def box12112_13_gram506_left : Option (Grid 12) := box12112_13_gram506_leftRows.map Grid.ofRows
private theorem box12112_13_gram506_left_eq : splitChild? row12112Orientation.signs box12112_13_gram494_right 0 0 3 6 (86575239000243) false = box12112_13_gram506_left := by decide +kernel

private def box12112_13_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram494_right 0 0 3 6 (86575239000243) true).map Grid.toRows)
private def box12112_13_gram506_right : Option (Grid 12) := box12112_13_gram506_rightRows.map Grid.ofRows
private theorem box12112_13_gram506_right_eq : splitChild? row12112Orientation.signs box12112_13_gram494_right 0 0 3 6 (86575239000243) true = box12112_13_gram506_right := by decide +kernel

private def box12112_13_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram506_left.bind (run row12112Orientation.signs 6 0x75215132b162516265326132))).map Grid.toRows)
private def box12112_13_gram507_run0 : Option (Grid 12) := box12112_13_gram507_run0Rows.map Grid.ofRows
private theorem box12112_13_gram507_run0_eq : (box12112_13_gram506_left.bind (run row12112Orientation.signs 6 0x75215132b162516265326132)) = box12112_13_gram507_run0 := by decide +kernel

private theorem box12112_13_gram507_run : box12112_13_gram506_left.bind (run row12112Orientation.signs 6 0x75215132b162516265326132) = box12112_13_gram507_run0 :=
  box12112_13_gram507_run0_eq

private def box12112_13_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram507_run0 0 0 2 8 (-133094883429633) false).map Grid.toRows)
private def box12112_13_gram507_left : Option (Grid 12) := box12112_13_gram507_leftRows.map Grid.ofRows
private theorem box12112_13_gram507_left_eq : splitChild? row12112Orientation.signs box12112_13_gram507_run0 0 0 2 8 (-133094883429633) false = box12112_13_gram507_left := by decide +kernel

private def box12112_13_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram507_run0 0 0 2 8 (-133094883429633) true).map Grid.toRows)
private def box12112_13_gram507_right : Option (Grid 12) := box12112_13_gram507_rightRows.map Grid.ofRows
private theorem box12112_13_gram507_right_eq : splitChild? row12112Orientation.signs box12112_13_gram507_run0 0 0 2 8 (-133094883429633) true = box12112_13_gram507_right := by decide +kernel

private def box12112_13_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram507_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_13_gram508_run0 : Option (Grid 12) := box12112_13_gram508_run0Rows.map Grid.ofRows
private theorem box12112_13_gram508_run0_eq : (box12112_13_gram507_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_13_gram508_run0 := by decide +kernel

private theorem box12112_13_gram508_run : box12112_13_gram507_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_13_gram508_run0 :=
  box12112_13_gram508_run0_eq

def box12112_13_gram508 : Tree 12 := .close 1 0x8032
private theorem box12112_13_gram508_checked : box12112_13_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram507_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram508_run (by decide +kernel)

private def box12112_13_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram507_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_13_gram509_run0 : Option (Grid 12) := box12112_13_gram509_run0Rows.map Grid.ofRows
private theorem box12112_13_gram509_run0_eq : (box12112_13_gram507_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b2637285)) = box12112_13_gram509_run0 := by decide +kernel

private theorem box12112_13_gram509_run : box12112_13_gram507_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b2637285) = box12112_13_gram509_run0 :=
  box12112_13_gram509_run0_eq

private def box12112_13_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram509_run0 0 0 2 3 (89813561425410) false).map Grid.toRows)
private def box12112_13_gram509_left : Option (Grid 12) := box12112_13_gram509_leftRows.map Grid.ofRows
private theorem box12112_13_gram509_left_eq : splitChild? row12112Orientation.signs box12112_13_gram509_run0 0 0 2 3 (89813561425410) false = box12112_13_gram509_left := by decide +kernel

private def box12112_13_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram509_run0 0 0 2 3 (89813561425410) true).map Grid.toRows)
private def box12112_13_gram509_right : Option (Grid 12) := box12112_13_gram509_rightRows.map Grid.ofRows
private theorem box12112_13_gram509_right_eq : splitChild? row12112Orientation.signs box12112_13_gram509_run0 0 0 2 3 (89813561425410) true = box12112_13_gram509_right := by decide +kernel

private def box12112_13_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram509_left.bind (run row12112Orientation.signs 30 0xb241b4214296b1a4b263b372b172b4324321643042304210b263b37240314321b263b37243914210a1947283b263b372936291626132603292712130))).map Grid.toRows)
private def box12112_13_gram510_run0 : Option (Grid 12) := box12112_13_gram510_run0Rows.map Grid.ofRows
private theorem box12112_13_gram510_run0_eq : (box12112_13_gram509_left.bind (run row12112Orientation.signs 30 0xb241b4214296b1a4b263b372b172b4324321643042304210b263b37240314321b263b37243914210a1947283b263b372936291626132603292712130)) = box12112_13_gram510_run0 := by decide +kernel

private theorem box12112_13_gram510_run : box12112_13_gram509_left.bind (run row12112Orientation.signs 30 0xb241b4214296b1a4b263b372b172b4324321643042304210b263b37240314321b263b37243914210a1947283b263b372936291626132603292712130) = box12112_13_gram510_run0 :=
  box12112_13_gram510_run0_eq

def box12112_13_gram510 : Tree 12 := .close 30 0xb241b4214296b1a4b263b372b172b4324321643042304210b263b37240314321b263b37243914210a1947283b263b372936291626132603292712130
private theorem box12112_13_gram510_checked : box12112_13_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram509_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram510_run (by decide +kernel)

private def box12112_13_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram509_right.bind (run row12112Orientation.signs 32 0xb42142969286b19442b3b263b372b172b9628632b432643242b192714321423032109286b263b972b372b1724251403143218690213042103210728391837183b2635182b37293629062863281325132603243919271907142517031213032107285728391837183b26370635182b372936281326032927175212130))).map Grid.toRows)
private def box12112_13_gram511_run0 : Option (Grid 12) := box12112_13_gram511_run0Rows.map Grid.ofRows
private theorem box12112_13_gram511_run0_eq : (box12112_13_gram509_right.bind (run row12112Orientation.signs 32 0xb42142969286b19442b3b263b372b172b9628632b432643242b192714321423032109286b263b972b372b1724251403143218690213042103210728391837183b2635182b37293629062863281325132603243919271907142517031213032107285728391837183b26370635182b372936281326032927175212130)) = box12112_13_gram511_run0 := by decide +kernel

private def box12112_13_gram511_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram511_run0.bind (run row12112Orientation.signs 30 0xb42142969286b19442b3b263b372b172b9628632b432643242b192714321423032109286b263b972b372b17242514031432186902130421032107283))).map Grid.toRows)
private def box12112_13_gram511_run32 : Option (Grid 12) := box12112_13_gram511_run32Rows.map Grid.ofRows
private theorem box12112_13_gram511_run32_eq : (box12112_13_gram511_run0.bind (run row12112Orientation.signs 30 0xb42142969286b19442b3b263b372b172b9628632b432643242b192714321423032109286b263b972b372b17242514031432186902130421032107283)) = box12112_13_gram511_run32 := by decide +kernel

private theorem box12112_13_gram511_run : box12112_13_gram509_right.bind (run row12112Orientation.signs 62 0xb42142969286b19442b3b263b372b172b9628632b432643242b192714321423032109286b263b972b372b1724251403143218690213042103210728391837183b2635182b37293629062863281325132603243919271907142517031213032107285728391837183b26370635182b372936281326032927175212130) = box12112_13_gram511_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0xb42142969286b19442b3b263b372b172b9628632b432643242b192714321423032109286b263b972b372b1724251403143218690213042103210728391837183b2635182b37293629062863281325132603243919271907142517031213032107285728391837183b26370635182b372936281326032927175212130 box12112_13_gram511_run0_eq (box12112_13_gram511_run32_eq)

def box12112_13_gram511 : Tree 12 := .close 62 0xb42142969286b19442b3b263b372b172b9628632b432643242b192714321423032109286b263b972b372b1724251403143218690213042103210728391837183b2635182b37293629062863281325132603243919271907142517031213032107285728391837183b26370635182b372936281326032927175212130
private theorem box12112_13_gram511_checked : box12112_13_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram509_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram511_run (by decide +kernel)

def box12112_13_gram509 : Tree 12 := .split 8 0xb263b372b263b372b263b372b2637285 2 3 (89813561425410) box12112_13_gram510 box12112_13_gram511
private theorem box12112_13_gram509_checked : box12112_13_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram507_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram509_run box12112_13_gram509_left_eq box12112_13_gram509_right_eq box12112_13_gram510_checked box12112_13_gram511_checked

def box12112_13_gram507 : Tree 12 := .split 6 0x75215132b162516265326132 2 8 (-133094883429633) box12112_13_gram508 box12112_13_gram509
private theorem box12112_13_gram507_checked : box12112_13_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram506_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram507_run box12112_13_gram507_left_eq box12112_13_gram507_right_eq box12112_13_gram508_checked box12112_13_gram509_checked

private def box12112_13_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram506_right.bind (run row12112Orientation.signs 7 0x7521b120b0635132516265326132))).map Grid.toRows)
private def box12112_13_gram512_run0 : Option (Grid 12) := box12112_13_gram512_run0Rows.map Grid.ofRows
private theorem box12112_13_gram512_run0_eq : (box12112_13_gram506_right.bind (run row12112Orientation.signs 7 0x7521b120b0635132516265326132)) = box12112_13_gram512_run0 := by decide +kernel

private theorem box12112_13_gram512_run : box12112_13_gram506_right.bind (run row12112Orientation.signs 7 0x7521b120b0635132516265326132) = box12112_13_gram512_run0 :=
  box12112_13_gram512_run0_eq

private def box12112_13_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram512_run0 0 0 2 8 (-133094883429633) false).map Grid.toRows)
private def box12112_13_gram512_left : Option (Grid 12) := box12112_13_gram512_leftRows.map Grid.ofRows
private theorem box12112_13_gram512_left_eq : splitChild? row12112Orientation.signs box12112_13_gram512_run0 0 0 2 8 (-133094883429633) false = box12112_13_gram512_left := by decide +kernel

private def box12112_13_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram512_run0 0 0 2 8 (-133094883429633) true).map Grid.toRows)
private def box12112_13_gram512_right : Option (Grid 12) := box12112_13_gram512_rightRows.map Grid.ofRows
private theorem box12112_13_gram512_right_eq : splitChild? row12112Orientation.signs box12112_13_gram512_run0 0 0 2 8 (-133094883429633) true = box12112_13_gram512_right := by decide +kernel

private def box12112_13_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram512_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_13_gram513_run0 : Option (Grid 12) := box12112_13_gram513_run0Rows.map Grid.ofRows
private theorem box12112_13_gram513_run0_eq : (box12112_13_gram512_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_13_gram513_run0 := by decide +kernel

private theorem box12112_13_gram513_run : box12112_13_gram512_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_13_gram513_run0 :=
  box12112_13_gram513_run0_eq

def box12112_13_gram513 : Tree 12 := .close 1 0x8032
private theorem box12112_13_gram513_checked : box12112_13_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram512_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram513_run (by decide +kernel)

private def box12112_13_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram512_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_13_gram514_run0 : Option (Grid 12) := box12112_13_gram514_run0Rows.map Grid.ofRows
private theorem box12112_13_gram514_run0_eq : (box12112_13_gram512_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b3727285b263)) = box12112_13_gram514_run0 := by decide +kernel

private theorem box12112_13_gram514_run : box12112_13_gram512_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b3727285b263) = box12112_13_gram514_run0 :=
  box12112_13_gram514_run0_eq

private def box12112_13_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram514_run0 0 0 2 3 (89813561425410) false).map Grid.toRows)
private def box12112_13_gram514_left : Option (Grid 12) := box12112_13_gram514_leftRows.map Grid.ofRows
private theorem box12112_13_gram514_left_eq : splitChild? row12112Orientation.signs box12112_13_gram514_run0 0 0 2 3 (89813561425410) false = box12112_13_gram514_left := by decide +kernel

private def box12112_13_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram514_run0 0 0 2 3 (89813561425410) true).map Grid.toRows)
private def box12112_13_gram514_right : Option (Grid 12) := box12112_13_gram514_rightRows.map Grid.ofRows
private theorem box12112_13_gram514_right_eq : splitChild? row12112Orientation.signs box12112_13_gram514_run0 0 0 2 3 (89813561425410) true = box12112_13_gram514_right := by decide +kernel

private def box12112_13_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram514_left.bind (run row12112Orientation.signs 32 0xb241b4214296b432645143214230421054bab432b13240314321b563b263b372b172b3624391421072857283b263b372b36293629162653261325132927175212130))).map Grid.toRows)
private def box12112_13_gram515_run0 : Option (Grid 12) := box12112_13_gram515_run0Rows.map Grid.ofRows
private theorem box12112_13_gram515_run0_eq : (box12112_13_gram514_left.bind (run row12112Orientation.signs 32 0xb241b4214296b432645143214230421054bab432b13240314321b563b263b372b172b3624391421072857283b263b372b36293629162653261325132927175212130)) = box12112_13_gram515_run0 := by decide +kernel

private def box12112_13_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram515_run0.bind (run row12112Orientation.signs 1 0xb241))).map Grid.toRows)
private def box12112_13_gram515_run32 : Option (Grid 12) := box12112_13_gram515_run32Rows.map Grid.ofRows
private theorem box12112_13_gram515_run32_eq : (box12112_13_gram515_run0.bind (run row12112Orientation.signs 1 0xb241)) = box12112_13_gram515_run32 := by decide +kernel

private theorem box12112_13_gram515_run : box12112_13_gram514_left.bind (run row12112Orientation.signs 33 0xb241b4214296b432645143214230421054bab432b13240314321b563b263b372b172b3624391421072857283b263b372b36293629162653261325132927175212130) = box12112_13_gram515_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb241b4214296b432645143214230421054bab432b13240314321b563b263b372b172b3624391421072857283b263b372b36293629162653261325132927175212130 box12112_13_gram515_run0_eq (box12112_13_gram515_run32_eq)

def box12112_13_gram515 : Tree 12 := .close 33 0xb241b4214296b432645143214230421054bab432b13240314321b563b263b372b172b3624391421072857283b263b372b36293629162653261325132927175212130
private theorem box12112_13_gram515_checked : box12112_13_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram514_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram515_run (by decide +kernel)

private def box12112_13_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram514_right.bind (run row12112Orientation.signs 32 0xb4214296b1a4b263b372b172a142b432a2b142b164514321423054bab563b2635182b372b1726532b43281326132403143212130421032107283b263b372513243914251213032107285a19472837183b2635182b372936291628132927175212130))).map Grid.toRows)
private def box12112_13_gram516_run0 : Option (Grid 12) := box12112_13_gram516_run0Rows.map Grid.ofRows
private theorem box12112_13_gram516_run0_eq : (box12112_13_gram514_right.bind (run row12112Orientation.signs 32 0xb4214296b1a4b263b372b172a142b432a2b142b164514321423054bab563b2635182b372b1726532b43281326132403143212130421032107283b263b372513243914251213032107285a19472837183b2635182b372936291628132927175212130)) = box12112_13_gram516_run0 := by decide +kernel

private def box12112_13_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram516_run0.bind (run row12112Orientation.signs 17 0xb4214296b1a4b263b372b172a142b432a2b142b164514321423054bab563b2635182))).map Grid.toRows)
private def box12112_13_gram516_run32 : Option (Grid 12) := box12112_13_gram516_run32Rows.map Grid.ofRows
private theorem box12112_13_gram516_run32_eq : (box12112_13_gram516_run0.bind (run row12112Orientation.signs 17 0xb4214296b1a4b263b372b172a142b432a2b142b164514321423054bab563b2635182)) = box12112_13_gram516_run32 := by decide +kernel

private theorem box12112_13_gram516_run : box12112_13_gram514_right.bind (run row12112Orientation.signs 49 0xb4214296b1a4b263b372b172a142b432a2b142b164514321423054bab563b2635182b372b1726532b43281326132403143212130421032107283b263b372513243914251213032107285a19472837183b2635182b372936291628132927175212130) = box12112_13_gram516_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb4214296b1a4b263b372b172a142b432a2b142b164514321423054bab563b2635182b372b1726532b43281326132403143212130421032107283b263b372513243914251213032107285a19472837183b2635182b372936291628132927175212130 box12112_13_gram516_run0_eq (box12112_13_gram516_run32_eq)

def box12112_13_gram516 : Tree 12 := .close 49 0xb4214296b1a4b263b372b172a142b432a2b142b164514321423054bab563b2635182b372b1726532b43281326132403143212130421032107283b263b372513243914251213032107285a19472837183b2635182b372936291628132927175212130
private theorem box12112_13_gram516_checked : box12112_13_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram514_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram516_run (by decide +kernel)

def box12112_13_gram514 : Tree 12 := .split 8 0xb263b372b263b372b263b3727285b263 2 3 (89813561425410) box12112_13_gram515 box12112_13_gram516
private theorem box12112_13_gram514_checked : box12112_13_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram512_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram514_run box12112_13_gram514_left_eq box12112_13_gram514_right_eq box12112_13_gram515_checked box12112_13_gram516_checked

def box12112_13_gram512 : Tree 12 := .split 7 0x7521b120b0635132516265326132 2 8 (-133094883429633) box12112_13_gram513 box12112_13_gram514
private theorem box12112_13_gram512_checked : box12112_13_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram506_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram512_run box12112_13_gram512_left_eq box12112_13_gram512_right_eq box12112_13_gram513_checked box12112_13_gram514_checked

def box12112_13_gram506 : Tree 12 := .split 0 0x0 3 6 (86575239000243) box12112_13_gram507 box12112_13_gram512
private theorem box12112_13_gram506_checked : box12112_13_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram494_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram506_run box12112_13_gram506_left_eq box12112_13_gram506_right_eq box12112_13_gram507_checked box12112_13_gram512_checked

def box12112_13_gram494 : Tree 12 := .split 13 0x3210728321303210613021303210425365826032823172302130 3 6 (62615499902883) box12112_13_gram495 box12112_13_gram506
theorem box12112_13_gram494_checked : box12112_13_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram374_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram494_run box12112_13_gram494_left_eq box12112_13_gram494_right_eq box12112_13_gram495_checked box12112_13_gram506_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
