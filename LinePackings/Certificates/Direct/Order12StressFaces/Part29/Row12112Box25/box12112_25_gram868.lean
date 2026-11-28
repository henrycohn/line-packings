module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram624_right.bind (run row12112Orientation.signs 10 0x3210728321303210613021303210425360322130))).map Grid.toRows)
private def box12112_25_gram868_run0 : Option (Grid 12) := box12112_25_gram868_run0Rows.map Grid.ofRows
private theorem box12112_25_gram868_run0_eq : (box12112_25_gram624_right.bind (run row12112Orientation.signs 10 0x3210728321303210613021303210425360322130)) = box12112_25_gram868_run0 := by decide +kernel

private theorem box12112_25_gram868_run : box12112_25_gram624_right.bind (run row12112Orientation.signs 10 0x3210728321303210613021303210425360322130) = box12112_25_gram868_run0 :=
  box12112_25_gram868_run0_eq

private def box12112_25_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram868_run0 0 0 3 6 (66910944753904) false).map Grid.toRows)
private def box12112_25_gram868_left : Option (Grid 12) := box12112_25_gram868_leftRows.map Grid.ofRows
private theorem box12112_25_gram868_left_eq : splitChild? row12112Orientation.signs box12112_25_gram868_run0 0 0 3 6 (66910944753904) false = box12112_25_gram868_left := by decide +kernel

private def box12112_25_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram868_run0 0 0 3 6 (66910944753904) true).map Grid.toRows)
private def box12112_25_gram868_right : Option (Grid 12) := box12112_25_gram868_rightRows.map Grid.ofRows
private theorem box12112_25_gram868_right_eq : splitChild? row12112Orientation.signs box12112_25_gram868_run0 0 0 3 6 (66910944753904) true = box12112_25_gram868_right := by decide +kernel

private theorem box12112_25_gram869_run : box12112_25_gram868_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram868_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram868_left

private def box12112_25_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram868_left 0 0 3 6 (43297677224781) false).map Grid.toRows)
private def box12112_25_gram869_left : Option (Grid 12) := box12112_25_gram869_leftRows.map Grid.ofRows
private theorem box12112_25_gram869_left_eq : splitChild? row12112Orientation.signs box12112_25_gram868_left 0 0 3 6 (43297677224781) false = box12112_25_gram869_left := by decide +kernel

private def box12112_25_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram868_left 0 0 3 6 (43297677224781) true).map Grid.toRows)
private def box12112_25_gram869_right : Option (Grid 12) := box12112_25_gram869_rightRows.map Grid.ofRows
private theorem box12112_25_gram869_right_eq : splitChild? row12112Orientation.signs box12112_25_gram868_left 0 0 3 6 (43297677224781) true = box12112_25_gram869_right := by decide +kernel

private def box12112_25_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram869_left.bind (run row12112Orientation.signs 2 0x86736032))).map Grid.toRows)
private def box12112_25_gram870_run0 : Option (Grid 12) := box12112_25_gram870_run0Rows.map Grid.ofRows
private theorem box12112_25_gram870_run0_eq : (box12112_25_gram869_left.bind (run row12112Orientation.signs 2 0x86736032)) = box12112_25_gram870_run0 := by decide +kernel

private theorem box12112_25_gram870_run : box12112_25_gram869_left.bind (run row12112Orientation.signs 2 0x86736032) = box12112_25_gram870_run0 :=
  box12112_25_gram870_run0_eq

private def box12112_25_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram870_run0 0 0 2 8 (-134338315037572) false).map Grid.toRows)
private def box12112_25_gram870_left : Option (Grid 12) := box12112_25_gram870_leftRows.map Grid.ofRows
private theorem box12112_25_gram870_left_eq : splitChild? row12112Orientation.signs box12112_25_gram870_run0 0 0 2 8 (-134338315037572) false = box12112_25_gram870_left := by decide +kernel

private def box12112_25_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram870_run0 0 0 2 8 (-134338315037572) true).map Grid.toRows)
private def box12112_25_gram870_right : Option (Grid 12) := box12112_25_gram870_rightRows.map Grid.ofRows
private theorem box12112_25_gram870_right_eq : splitChild? row12112Orientation.signs box12112_25_gram870_run0 0 0 2 8 (-134338315037572) true = box12112_25_gram870_right := by decide +kernel

private def box12112_25_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram870_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram871_run0 : Option (Grid 12) := box12112_25_gram871_run0Rows.map Grid.ofRows
private theorem box12112_25_gram871_run0_eq : (box12112_25_gram870_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram871_run0 := by decide +kernel

private theorem box12112_25_gram871_run : box12112_25_gram870_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram871_run0 :=
  box12112_25_gram871_run0_eq

def box12112_25_gram871 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram871_checked : box12112_25_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram870_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram871_run (by decide +kernel)

private def box12112_25_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram870_right.bind (run row12112Orientation.signs 10 0x9172728575217285513275215120506365825082))).map Grid.toRows)
private def box12112_25_gram872_run0 : Option (Grid 12) := box12112_25_gram872_run0Rows.map Grid.ofRows
private theorem box12112_25_gram872_run0_eq : (box12112_25_gram870_right.bind (run row12112Orientation.signs 10 0x9172728575217285513275215120506365825082)) = box12112_25_gram872_run0 := by decide +kernel

private theorem box12112_25_gram872_run : box12112_25_gram870_right.bind (run row12112Orientation.signs 10 0x9172728575217285513275215120506365825082) = box12112_25_gram872_run0 :=
  box12112_25_gram872_run0_eq

private def box12112_25_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram872_run0 0 0 2 3 (92788420506728) false).map Grid.toRows)
private def box12112_25_gram872_left : Option (Grid 12) := box12112_25_gram872_leftRows.map Grid.ofRows
private theorem box12112_25_gram872_left_eq : splitChild? row12112Orientation.signs box12112_25_gram872_run0 0 0 2 3 (92788420506728) false = box12112_25_gram872_left := by decide +kernel

private def box12112_25_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram872_run0 0 0 2 3 (92788420506728) true).map Grid.toRows)
private def box12112_25_gram872_right : Option (Grid 12) := box12112_25_gram872_rightRows.map Grid.ofRows
private theorem box12112_25_gram872_right_eq : splitChild? row12112Orientation.signs box12112_25_gram872_run0 0 0 2 3 (92788420506728) true = box12112_25_gram872_right := by decide +kernel

private def box12112_25_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram872_left.bind (run row12112Orientation.signs 15 0x306161946430403143214391421091839382936281326132603292712130))).map Grid.toRows)
private def box12112_25_gram873_run0 : Option (Grid 12) := box12112_25_gram873_run0Rows.map Grid.ofRows
private theorem box12112_25_gram873_run0_eq : (box12112_25_gram872_left.bind (run row12112Orientation.signs 15 0x306161946430403143214391421091839382936281326132603292712130)) = box12112_25_gram873_run0 := by decide +kernel

private theorem box12112_25_gram873_run : box12112_25_gram872_left.bind (run row12112Orientation.signs 15 0x306161946430403143214391421091839382936281326132603292712130) = box12112_25_gram873_run0 :=
  box12112_25_gram873_run0_eq

def box12112_25_gram873 : Tree 12 := .close 15 0x306161946430403143214391421091839382936281326132603292712130
private theorem box12112_25_gram873_checked : box12112_25_gram873.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram872_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram873_run (by decide +kernel)

private def box12112_25_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram872_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram874_run0 : Option (Grid 12) := box12112_25_gram874_run0Rows.map Grid.ofRows
private theorem box12112_25_gram874_run0_eq : (box12112_25_gram872_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram874_run0 := by decide +kernel

private theorem box12112_25_gram874_run : box12112_25_gram872_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram874_run0 :=
  box12112_25_gram874_run0_eq

def box12112_25_gram874 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram874_checked : box12112_25_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram872_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram874_run (by decide +kernel)

def box12112_25_gram872 : Tree 12 := .split 10 0x9172728575217285513275215120506365825082 2 3 (92788420506728) box12112_25_gram873 box12112_25_gram874
private theorem box12112_25_gram872_checked : box12112_25_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram870_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram872_run box12112_25_gram872_left_eq box12112_25_gram872_right_eq box12112_25_gram873_checked box12112_25_gram874_checked

def box12112_25_gram870 : Tree 12 := .split 2 0x86736032 2 8 (-134338315037572) box12112_25_gram871 box12112_25_gram872
private theorem box12112_25_gram870_checked : box12112_25_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram869_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram870_run box12112_25_gram870_left_eq box12112_25_gram870_right_eq box12112_25_gram871_checked box12112_25_gram872_checked

private def box12112_25_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram869_right.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_25_gram875_run0 : Option (Grid 12) := box12112_25_gram875_run0Rows.map Grid.ofRows
private theorem box12112_25_gram875_run0_eq : (box12112_25_gram869_right.bind (run row12112Orientation.signs 1 0x6032)) = box12112_25_gram875_run0 := by decide +kernel

private theorem box12112_25_gram875_run : box12112_25_gram869_right.bind (run row12112Orientation.signs 1 0x6032) = box12112_25_gram875_run0 :=
  box12112_25_gram875_run0_eq

private def box12112_25_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram875_run0 0 0 2 8 (-134338315037572) false).map Grid.toRows)
private def box12112_25_gram875_left : Option (Grid 12) := box12112_25_gram875_leftRows.map Grid.ofRows
private theorem box12112_25_gram875_left_eq : splitChild? row12112Orientation.signs box12112_25_gram875_run0 0 0 2 8 (-134338315037572) false = box12112_25_gram875_left := by decide +kernel

private def box12112_25_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram875_run0 0 0 2 8 (-134338315037572) true).map Grid.toRows)
private def box12112_25_gram875_right : Option (Grid 12) := box12112_25_gram875_rightRows.map Grid.ofRows
private theorem box12112_25_gram875_right_eq : splitChild? row12112Orientation.signs box12112_25_gram875_run0 0 0 2 8 (-134338315037572) true = box12112_25_gram875_right := by decide +kernel

private def box12112_25_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram875_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram876_run0 : Option (Grid 12) := box12112_25_gram876_run0Rows.map Grid.ofRows
private theorem box12112_25_gram876_run0_eq : (box12112_25_gram875_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram876_run0 := by decide +kernel

private theorem box12112_25_gram876_run : box12112_25_gram875_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram876_run0 :=
  box12112_25_gram876_run0_eq

def box12112_25_gram876 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram876_checked : box12112_25_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram875_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram876_run (by decide +kernel)

private def box12112_25_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram875_right.bind (run row12112Orientation.signs 4 0x5120506365828632))).map Grid.toRows)
private def box12112_25_gram877_run0 : Option (Grid 12) := box12112_25_gram877_run0Rows.map Grid.ofRows
private theorem box12112_25_gram877_run0_eq : (box12112_25_gram875_right.bind (run row12112Orientation.signs 4 0x5120506365828632)) = box12112_25_gram877_run0 := by decide +kernel

private theorem box12112_25_gram877_run : box12112_25_gram875_right.bind (run row12112Orientation.signs 4 0x5120506365828632) = box12112_25_gram877_run0 :=
  box12112_25_gram877_run0_eq

private def box12112_25_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram877_run0 0 0 2 3 (92788420506728) false).map Grid.toRows)
private def box12112_25_gram877_left : Option (Grid 12) := box12112_25_gram877_leftRows.map Grid.ofRows
private theorem box12112_25_gram877_left_eq : splitChild? row12112Orientation.signs box12112_25_gram877_run0 0 0 2 3 (92788420506728) false = box12112_25_gram877_left := by decide +kernel

private def box12112_25_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram877_run0 0 0 2 3 (92788420506728) true).map Grid.toRows)
private def box12112_25_gram877_right : Option (Grid 12) := box12112_25_gram877_rightRows.map Grid.ofRows
private theorem box12112_25_gram877_right_eq : splitChild? row12112Orientation.signs box12112_25_gram877_run0 0 0 2 3 (92788420506728) true = box12112_25_gram877_right := by decide +kernel

private def box12112_25_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram877_left.bind (run row12112Orientation.signs 17 0x42104031439191839362927172859183752172839362b16281326132513292712130))).map Grid.toRows)
private def box12112_25_gram878_run0 : Option (Grid 12) := box12112_25_gram878_run0Rows.map Grid.ofRows
private theorem box12112_25_gram878_run0_eq : (box12112_25_gram877_left.bind (run row12112Orientation.signs 17 0x42104031439191839362927172859183752172839362b16281326132513292712130)) = box12112_25_gram878_run0 := by decide +kernel

private theorem box12112_25_gram878_run : box12112_25_gram877_left.bind (run row12112Orientation.signs 17 0x42104031439191839362927172859183752172839362b16281326132513292712130) = box12112_25_gram878_run0 :=
  box12112_25_gram878_run0_eq

private def box12112_25_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram878_run0 0 0 3 6 (55104310989342) false).map Grid.toRows)
private def box12112_25_gram878_left : Option (Grid 12) := box12112_25_gram878_leftRows.map Grid.ofRows
private theorem box12112_25_gram878_left_eq : splitChild? row12112Orientation.signs box12112_25_gram878_run0 0 0 3 6 (55104310989342) false = box12112_25_gram878_left := by decide +kernel

private def box12112_25_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram878_run0 0 0 3 6 (55104310989342) true).map Grid.toRows)
private def box12112_25_gram878_right : Option (Grid 12) := box12112_25_gram878_rightRows.map Grid.ofRows
private theorem box12112_25_gram878_right_eq : splitChild? row12112Orientation.signs box12112_25_gram878_run0 0 0 3 6 (55104310989342) true = box12112_25_gram878_right := by decide +kernel

private def box12112_25_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram878_left.bind (run row12112Orientation.signs 11 0x30616194643040634031432164304391918393626032))).map Grid.toRows)
private def box12112_25_gram879_run0 : Option (Grid 12) := box12112_25_gram879_run0Rows.map Grid.ofRows
private theorem box12112_25_gram879_run0_eq : (box12112_25_gram878_left.bind (run row12112Orientation.signs 11 0x30616194643040634031432164304391918393626032)) = box12112_25_gram879_run0 := by decide +kernel

private theorem box12112_25_gram879_run : box12112_25_gram878_left.bind (run row12112Orientation.signs 11 0x30616194643040634031432164304391918393626032) = box12112_25_gram879_run0 :=
  box12112_25_gram879_run0_eq

def box12112_25_gram879 : Tree 12 := .close 11 0x30616194643040634031432164304391918393626032
private theorem box12112_25_gram879_checked : box12112_25_gram879.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram878_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram879_run (by decide +kernel)

private def box12112_25_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram878_right.bind (run row12112Orientation.signs 25 0xb241b4214230b2634263b372b172b432403143214296b263b37264304210b263b37240314321b263b37243919183b2639362))).map Grid.toRows)
private def box12112_25_gram880_run0 : Option (Grid 12) := box12112_25_gram880_run0Rows.map Grid.ofRows
private theorem box12112_25_gram880_run0_eq : (box12112_25_gram878_right.bind (run row12112Orientation.signs 25 0xb241b4214230b2634263b372b172b432403143214296b263b37264304210b263b37240314321b263b37243919183b2639362)) = box12112_25_gram880_run0 := by decide +kernel

private theorem box12112_25_gram880_run : box12112_25_gram878_right.bind (run row12112Orientation.signs 25 0xb241b4214230b2634263b372b172b432403143214296b263b37264304210b263b37240314321b263b37243919183b2639362) = box12112_25_gram880_run0 :=
  box12112_25_gram880_run0_eq

def box12112_25_gram880 : Tree 12 := .close 25 0xb241b4214230b2634263b372b172b432403143214296b263b37264304210b263b37240314321b263b37243919183b2639362
private theorem box12112_25_gram880_checked : box12112_25_gram880.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram878_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram880_run (by decide +kernel)

def box12112_25_gram878 : Tree 12 := .split 17 0x42104031439191839362927172859183752172839362b16281326132513292712130 3 6 (55104310989342) box12112_25_gram879 box12112_25_gram880
private theorem box12112_25_gram878_checked : box12112_25_gram878.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram877_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram878_run box12112_25_gram878_left_eq box12112_25_gram878_right_eq box12112_25_gram879_checked box12112_25_gram880_checked

private def box12112_25_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram877_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram881_run0 : Option (Grid 12) := box12112_25_gram881_run0Rows.map Grid.ofRows
private theorem box12112_25_gram881_run0_eq : (box12112_25_gram877_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram881_run0 := by decide +kernel

private theorem box12112_25_gram881_run : box12112_25_gram877_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram881_run0 :=
  box12112_25_gram881_run0_eq

def box12112_25_gram881 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram881_checked : box12112_25_gram881.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram877_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram881_run (by decide +kernel)

def box12112_25_gram877 : Tree 12 := .split 4 0x5120506365828632 2 3 (92788420506728) box12112_25_gram878 box12112_25_gram881
private theorem box12112_25_gram877_checked : box12112_25_gram877.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram875_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram877_run box12112_25_gram877_left_eq box12112_25_gram877_right_eq box12112_25_gram878_checked box12112_25_gram881_checked

def box12112_25_gram875 : Tree 12 := .split 1 0x6032 2 8 (-134338315037572) box12112_25_gram876 box12112_25_gram877
private theorem box12112_25_gram875_checked : box12112_25_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram869_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram875_run box12112_25_gram875_left_eq box12112_25_gram875_right_eq box12112_25_gram876_checked box12112_25_gram877_checked

def box12112_25_gram869 : Tree 12 := .split 0 0x0 3 6 (43297677224781) box12112_25_gram870 box12112_25_gram875
private theorem box12112_25_gram869_checked : box12112_25_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram868_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram869_run box12112_25_gram869_left_eq box12112_25_gram869_right_eq box12112_25_gram870_checked box12112_25_gram875_checked

private theorem box12112_25_gram882_run : box12112_25_gram868_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram868_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram868_right

private def box12112_25_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram868_right 0 0 3 6 (90524212283026) false).map Grid.toRows)
private def box12112_25_gram882_left : Option (Grid 12) := box12112_25_gram882_leftRows.map Grid.ofRows
private theorem box12112_25_gram882_left_eq : splitChild? row12112Orientation.signs box12112_25_gram868_right 0 0 3 6 (90524212283026) false = box12112_25_gram882_left := by decide +kernel

private def box12112_25_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram868_right 0 0 3 6 (90524212283026) true).map Grid.toRows)
private def box12112_25_gram882_right : Option (Grid 12) := box12112_25_gram882_rightRows.map Grid.ofRows
private theorem box12112_25_gram882_right_eq : splitChild? row12112Orientation.signs box12112_25_gram868_right 0 0 3 6 (90524212283026) true = box12112_25_gram882_right := by decide +kernel

private def box12112_25_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram882_left.bind (run row12112Orientation.signs 2 0x86736032))).map Grid.toRows)
private def box12112_25_gram883_run0 : Option (Grid 12) := box12112_25_gram883_run0Rows.map Grid.ofRows
private theorem box12112_25_gram883_run0_eq : (box12112_25_gram882_left.bind (run row12112Orientation.signs 2 0x86736032)) = box12112_25_gram883_run0 := by decide +kernel

private theorem box12112_25_gram883_run : box12112_25_gram882_left.bind (run row12112Orientation.signs 2 0x86736032) = box12112_25_gram883_run0 :=
  box12112_25_gram883_run0_eq

private def box12112_25_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram883_run0 0 0 2 8 (-134338315037572) false).map Grid.toRows)
private def box12112_25_gram883_left : Option (Grid 12) := box12112_25_gram883_leftRows.map Grid.ofRows
private theorem box12112_25_gram883_left_eq : splitChild? row12112Orientation.signs box12112_25_gram883_run0 0 0 2 8 (-134338315037572) false = box12112_25_gram883_left := by decide +kernel

private def box12112_25_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram883_run0 0 0 2 8 (-134338315037572) true).map Grid.toRows)
private def box12112_25_gram883_right : Option (Grid 12) := box12112_25_gram883_rightRows.map Grid.ofRows
private theorem box12112_25_gram883_right_eq : splitChild? row12112Orientation.signs box12112_25_gram883_run0 0 0 2 8 (-134338315037572) true = box12112_25_gram883_right := by decide +kernel

private def box12112_25_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram883_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram884_run0 : Option (Grid 12) := box12112_25_gram884_run0Rows.map Grid.ofRows
private theorem box12112_25_gram884_run0_eq : (box12112_25_gram883_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram884_run0 := by decide +kernel

private theorem box12112_25_gram884_run : box12112_25_gram883_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram884_run0 :=
  box12112_25_gram884_run0_eq

def box12112_25_gram884 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram884_checked : box12112_25_gram884.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram883_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram884_run (by decide +kernel)

private def box12112_25_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram883_right.bind (run row12112Orientation.signs 3 0x512050636582))).map Grid.toRows)
private def box12112_25_gram885_run0 : Option (Grid 12) := box12112_25_gram885_run0Rows.map Grid.ofRows
private theorem box12112_25_gram885_run0_eq : (box12112_25_gram883_right.bind (run row12112Orientation.signs 3 0x512050636582)) = box12112_25_gram885_run0 := by decide +kernel

private theorem box12112_25_gram885_run : box12112_25_gram883_right.bind (run row12112Orientation.signs 3 0x512050636582) = box12112_25_gram885_run0 :=
  box12112_25_gram885_run0_eq

private def box12112_25_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram885_run0 0 0 2 3 (92788420506728) false).map Grid.toRows)
private def box12112_25_gram885_left : Option (Grid 12) := box12112_25_gram885_leftRows.map Grid.ofRows
private theorem box12112_25_gram885_left_eq : splitChild? row12112Orientation.signs box12112_25_gram885_run0 0 0 2 3 (92788420506728) false = box12112_25_gram885_left := by decide +kernel

private def box12112_25_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram885_run0 0 0 2 3 (92788420506728) true).map Grid.toRows)
private def box12112_25_gram885_right : Option (Grid 12) := box12112_25_gram885_rightRows.map Grid.ofRows
private theorem box12112_25_gram885_right_eq : splitChild? row12112Orientation.signs box12112_25_gram885_run0 0 0 2 3 (92788420506728) true = box12112_25_gram885_right := by decide +kernel

private def box12112_25_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram885_left.bind (run row12112Orientation.signs 20 0xb263b3724210b263b37292714031728543917521b1607283b263b063936291626132513292712130))).map Grid.toRows)
private def box12112_25_gram886_run0 : Option (Grid 12) := box12112_25_gram886_run0Rows.map Grid.ofRows
private theorem box12112_25_gram886_run0_eq : (box12112_25_gram885_left.bind (run row12112Orientation.signs 20 0xb263b3724210b263b37292714031728543917521b1607283b263b063936291626132513292712130)) = box12112_25_gram886_run0 := by decide +kernel

private theorem box12112_25_gram886_run : box12112_25_gram885_left.bind (run row12112Orientation.signs 20 0xb263b3724210b263b37292714031728543917521b1607283b263b063936291626132513292712130) = box12112_25_gram886_run0 :=
  box12112_25_gram886_run0_eq

private def box12112_25_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram886_run0 0 0 3 6 (78717578518465) false).map Grid.toRows)
private def box12112_25_gram886_left : Option (Grid 12) := box12112_25_gram886_leftRows.map Grid.ofRows
private theorem box12112_25_gram886_left_eq : splitChild? row12112Orientation.signs box12112_25_gram886_run0 0 0 3 6 (78717578518465) false = box12112_25_gram886_left := by decide +kernel

private def box12112_25_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram886_run0 0 0 3 6 (78717578518465) true).map Grid.toRows)
private def box12112_25_gram886_right : Option (Grid 12) := box12112_25_gram886_rightRows.map Grid.ofRows
private theorem box12112_25_gram886_right_eq : splitChild? row12112Orientation.signs box12112_25_gram886_run0 0 0 3 6 (78717578518465) true = box12112_25_gram886_right := by decide +kernel

private def box12112_25_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram886_left.bind (run row12112Orientation.signs 2 0x91626132))).map Grid.toRows)
private def box12112_25_gram887_run0 : Option (Grid 12) := box12112_25_gram887_run0Rows.map Grid.ofRows
private theorem box12112_25_gram887_run0_eq : (box12112_25_gram886_left.bind (run row12112Orientation.signs 2 0x91626132)) = box12112_25_gram887_run0 := by decide +kernel

private theorem box12112_25_gram887_run : box12112_25_gram886_left.bind (run row12112Orientation.signs 2 0x91626132) = box12112_25_gram887_run0 :=
  box12112_25_gram887_run0_eq

private def box12112_25_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram887_run0 0 0 2 8 (-126100541088716) false).map Grid.toRows)
private def box12112_25_gram887_left : Option (Grid 12) := box12112_25_gram887_leftRows.map Grid.ofRows
private theorem box12112_25_gram887_left_eq : splitChild? row12112Orientation.signs box12112_25_gram887_run0 0 0 2 8 (-126100541088716) false = box12112_25_gram887_left := by decide +kernel

private def box12112_25_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram887_run0 0 0 2 8 (-126100541088716) true).map Grid.toRows)
private def box12112_25_gram887_right : Option (Grid 12) := box12112_25_gram887_rightRows.map Grid.ofRows
private theorem box12112_25_gram887_right_eq : splitChild? row12112Orientation.signs box12112_25_gram887_run0 0 0 2 8 (-126100541088716) true = box12112_25_gram887_right := by decide +kernel

private def box12112_25_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram887_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram888_run0 : Option (Grid 12) := box12112_25_gram888_run0Rows.map Grid.ofRows
private theorem box12112_25_gram888_run0_eq : (box12112_25_gram887_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram888_run0 := by decide +kernel

private theorem box12112_25_gram888_run : box12112_25_gram887_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram888_run0 :=
  box12112_25_gram888_run0_eq

def box12112_25_gram888 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram888_checked : box12112_25_gram888.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram887_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram888_run (by decide +kernel)

private def box12112_25_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram887_right.bind (run row12112Orientation.signs 3 0xb26343919362))).map Grid.toRows)
private def box12112_25_gram889_run0 : Option (Grid 12) := box12112_25_gram889_run0Rows.map Grid.ofRows
private theorem box12112_25_gram889_run0_eq : (box12112_25_gram887_right.bind (run row12112Orientation.signs 3 0xb26343919362)) = box12112_25_gram889_run0 := by decide +kernel

private theorem box12112_25_gram889_run : box12112_25_gram887_right.bind (run row12112Orientation.signs 3 0xb26343919362) = box12112_25_gram889_run0 :=
  box12112_25_gram889_run0_eq

private def box12112_25_gram889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram889_run0 0 0 2 3 (85283552814340) false).map Grid.toRows)
private def box12112_25_gram889_left : Option (Grid 12) := box12112_25_gram889_leftRows.map Grid.ofRows
private theorem box12112_25_gram889_left_eq : splitChild? row12112Orientation.signs box12112_25_gram889_run0 0 0 2 3 (85283552814340) false = box12112_25_gram889_left := by decide +kernel

private def box12112_25_gram889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram889_run0 0 0 2 3 (85283552814340) true).map Grid.toRows)
private def box12112_25_gram889_right : Option (Grid 12) := box12112_25_gram889_rightRows.map Grid.ofRows
private theorem box12112_25_gram889_right_eq : splitChild? row12112Orientation.signs box12112_25_gram889_run0 0 0 2 3 (85283552814340) true = box12112_25_gram889_right := by decide +kernel

private def box12112_25_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram889_left.bind (run row12112Orientation.signs 18 0xb241b4214296b263b372b172b432643042107183b263b372815251326032403143212130))).map Grid.toRows)
private def box12112_25_gram890_run0 : Option (Grid 12) := box12112_25_gram890_run0Rows.map Grid.ofRows
private theorem box12112_25_gram890_run0_eq : (box12112_25_gram889_left.bind (run row12112Orientation.signs 18 0xb241b4214296b263b372b172b432643042107183b263b372815251326032403143212130)) = box12112_25_gram890_run0 := by decide +kernel

private theorem box12112_25_gram890_run : box12112_25_gram889_left.bind (run row12112Orientation.signs 18 0xb241b4214296b263b372b172b432643042107183b263b372815251326032403143212130) = box12112_25_gram890_run0 :=
  box12112_25_gram890_run0_eq

def box12112_25_gram890 : Tree 12 := .close 18 0xb241b4214296b263b372b172b432643042107183b263b372815251326032403143212130
private theorem box12112_25_gram890_checked : box12112_25_gram890.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram889_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram890_run (by decide +kernel)

private def box12112_25_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram889_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram891_run0 : Option (Grid 12) := box12112_25_gram891_run0Rows.map Grid.ofRows
private theorem box12112_25_gram891_run0_eq : (box12112_25_gram889_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram891_run0 := by decide +kernel

private theorem box12112_25_gram891_run : box12112_25_gram889_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram891_run0 :=
  box12112_25_gram891_run0_eq

def box12112_25_gram891 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram891_checked : box12112_25_gram891.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram889_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram891_run (by decide +kernel)

def box12112_25_gram889 : Tree 12 := .split 3 0xb26343919362 2 3 (85283552814340) box12112_25_gram890 box12112_25_gram891
private theorem box12112_25_gram889_checked : box12112_25_gram889.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram887_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram889_run box12112_25_gram889_left_eq box12112_25_gram889_right_eq box12112_25_gram890_checked box12112_25_gram891_checked

def box12112_25_gram887 : Tree 12 := .split 2 0x91626132 2 8 (-126100541088716) box12112_25_gram888 box12112_25_gram889
private theorem box12112_25_gram887_checked : box12112_25_gram887.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram886_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram887_run box12112_25_gram887_left_eq box12112_25_gram887_right_eq box12112_25_gram888_checked box12112_25_gram889_checked

private def box12112_25_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram886_right.bind (run row12112Orientation.signs 29 0xb241b4214263b1724321643042304296b263b372b43240314321643042304210b263b37240314321b263b3724391b263b3729362916261326032))).map Grid.toRows)
private def box12112_25_gram892_run0 : Option (Grid 12) := box12112_25_gram892_run0Rows.map Grid.ofRows
private theorem box12112_25_gram892_run0_eq : (box12112_25_gram886_right.bind (run row12112Orientation.signs 29 0xb241b4214263b1724321643042304296b263b372b43240314321643042304210b263b37240314321b263b3724391b263b3729362916261326032)) = box12112_25_gram892_run0 := by decide +kernel

private theorem box12112_25_gram892_run : box12112_25_gram886_right.bind (run row12112Orientation.signs 29 0xb241b4214263b1724321643042304296b263b372b43240314321643042304210b263b37240314321b263b3724391b263b3729362916261326032) = box12112_25_gram892_run0 :=
  box12112_25_gram892_run0_eq

def box12112_25_gram892 : Tree 12 := .close 29 0xb241b4214263b1724321643042304296b263b372b43240314321643042304210b263b37240314321b263b3724391b263b3729362916261326032
private theorem box12112_25_gram892_checked : box12112_25_gram892.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram886_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram892_run (by decide +kernel)

def box12112_25_gram886 : Tree 12 := .split 20 0xb263b3724210b263b37292714031728543917521b1607283b263b063936291626132513292712130 3 6 (78717578518465) box12112_25_gram887 box12112_25_gram892
private theorem box12112_25_gram886_checked : box12112_25_gram886.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram885_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram886_run box12112_25_gram886_left_eq box12112_25_gram886_right_eq box12112_25_gram887_checked box12112_25_gram892_checked

private def box12112_25_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram885_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram893_run0 : Option (Grid 12) := box12112_25_gram893_run0Rows.map Grid.ofRows
private theorem box12112_25_gram893_run0_eq : (box12112_25_gram885_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram893_run0 := by decide +kernel

private theorem box12112_25_gram893_run : box12112_25_gram885_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram893_run0 :=
  box12112_25_gram893_run0_eq

def box12112_25_gram893 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram893_checked : box12112_25_gram893.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram885_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram893_run (by decide +kernel)

def box12112_25_gram885 : Tree 12 := .split 3 0x512050636582 2 3 (92788420506728) box12112_25_gram886 box12112_25_gram893
private theorem box12112_25_gram885_checked : box12112_25_gram885.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram883_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram885_run box12112_25_gram885_left_eq box12112_25_gram885_right_eq box12112_25_gram886_checked box12112_25_gram893_checked

def box12112_25_gram883 : Tree 12 := .split 2 0x86736032 2 8 (-134338315037572) box12112_25_gram884 box12112_25_gram885
private theorem box12112_25_gram883_checked : box12112_25_gram883.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram882_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram883_run box12112_25_gram883_left_eq box12112_25_gram883_right_eq box12112_25_gram884_checked box12112_25_gram885_checked

private def box12112_25_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram882_right.bind (run row12112Orientation.signs 3 0xb120b0636032))).map Grid.toRows)
private def box12112_25_gram894_run0 : Option (Grid 12) := box12112_25_gram894_run0Rows.map Grid.ofRows
private theorem box12112_25_gram894_run0_eq : (box12112_25_gram882_right.bind (run row12112Orientation.signs 3 0xb120b0636032)) = box12112_25_gram894_run0 := by decide +kernel

private theorem box12112_25_gram894_run : box12112_25_gram882_right.bind (run row12112Orientation.signs 3 0xb120b0636032) = box12112_25_gram894_run0 :=
  box12112_25_gram894_run0_eq

private def box12112_25_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram894_run0 0 0 2 8 (-134338315037572) false).map Grid.toRows)
private def box12112_25_gram894_left : Option (Grid 12) := box12112_25_gram894_leftRows.map Grid.ofRows
private theorem box12112_25_gram894_left_eq : splitChild? row12112Orientation.signs box12112_25_gram894_run0 0 0 2 8 (-134338315037572) false = box12112_25_gram894_left := by decide +kernel

private def box12112_25_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram894_run0 0 0 2 8 (-134338315037572) true).map Grid.toRows)
private def box12112_25_gram894_right : Option (Grid 12) := box12112_25_gram894_rightRows.map Grid.ofRows
private theorem box12112_25_gram894_right_eq : splitChild? row12112Orientation.signs box12112_25_gram894_run0 0 0 2 8 (-134338315037572) true = box12112_25_gram894_right := by decide +kernel

private def box12112_25_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram894_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram895_run0 : Option (Grid 12) := box12112_25_gram895_run0Rows.map Grid.ofRows
private theorem box12112_25_gram895_run0_eq : (box12112_25_gram894_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram895_run0 := by decide +kernel

private theorem box12112_25_gram895_run : box12112_25_gram894_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram895_run0 :=
  box12112_25_gram895_run0_eq

def box12112_25_gram895 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram895_checked : box12112_25_gram895.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram894_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram895_run (by decide +kernel)

private def box12112_25_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram894_right.bind (run row12112Orientation.signs 4 0x5120506365828673))).map Grid.toRows)
private def box12112_25_gram896_run0 : Option (Grid 12) := box12112_25_gram896_run0Rows.map Grid.ofRows
private theorem box12112_25_gram896_run0_eq : (box12112_25_gram894_right.bind (run row12112Orientation.signs 4 0x5120506365828673)) = box12112_25_gram896_run0 := by decide +kernel

private theorem box12112_25_gram896_run : box12112_25_gram894_right.bind (run row12112Orientation.signs 4 0x5120506365828673) = box12112_25_gram896_run0 :=
  box12112_25_gram896_run0_eq

private def box12112_25_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram896_run0 0 0 2 3 (92788420506728) false).map Grid.toRows)
private def box12112_25_gram896_left : Option (Grid 12) := box12112_25_gram896_leftRows.map Grid.ofRows
private theorem box12112_25_gram896_left_eq : splitChild? row12112Orientation.signs box12112_25_gram896_run0 0 0 2 3 (92788420506728) false = box12112_25_gram896_left := by decide +kernel

private def box12112_25_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram896_run0 0 0 2 3 (92788420506728) true).map Grid.toRows)
private def box12112_25_gram896_right : Option (Grid 12) := box12112_25_gram896_rightRows.map Grid.ofRows
private theorem box12112_25_gram896_right_eq : splitChild? row12112Orientation.signs box12112_25_gram896_run0 0 0 2 3 (92788420506728) true = box12112_25_gram896_right := by decide +kernel

private def box12112_25_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram896_left.bind (run row12112Orientation.signs 16 0xb263b3724210403172854391927175217283b263936291626132513292712130))).map Grid.toRows)
private def box12112_25_gram897_run0 : Option (Grid 12) := box12112_25_gram897_run0Rows.map Grid.ofRows
private theorem box12112_25_gram897_run0_eq : (box12112_25_gram896_left.bind (run row12112Orientation.signs 16 0xb263b3724210403172854391927175217283b263936291626132513292712130)) = box12112_25_gram897_run0 := by decide +kernel

private theorem box12112_25_gram897_run : box12112_25_gram896_left.bind (run row12112Orientation.signs 16 0xb263b3724210403172854391927175217283b263936291626132513292712130) = box12112_25_gram897_run0 :=
  box12112_25_gram897_run0_eq

private def box12112_25_gram897_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram897_run0 0 0 3 6 (102330846047587) false).map Grid.toRows)
private def box12112_25_gram897_left : Option (Grid 12) := box12112_25_gram897_leftRows.map Grid.ofRows
private theorem box12112_25_gram897_left_eq : splitChild? row12112Orientation.signs box12112_25_gram897_run0 0 0 3 6 (102330846047587) false = box12112_25_gram897_left := by decide +kernel

private def box12112_25_gram897_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram897_run0 0 0 3 6 (102330846047587) true).map Grid.toRows)
private def box12112_25_gram897_right : Option (Grid 12) := box12112_25_gram897_rightRows.map Grid.ofRows
private theorem box12112_25_gram897_right_eq : splitChild? row12112Orientation.signs box12112_25_gram897_run0 0 0 3 6 (102330846047587) true = box12112_25_gram897_right := by decide +kernel

private def box12112_25_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram897_left.bind (run row12112Orientation.signs 32 0xb172b14242b1b241b42142304296b172645140314321423054ba4296b563b263b372b362b43240314321643042304210b263b37240314321b263b372b3624391b263b3729362653261326032))).map Grid.toRows)
private def box12112_25_gram898_run0 : Option (Grid 12) := box12112_25_gram898_run0Rows.map Grid.ofRows
private theorem box12112_25_gram898_run0_eq : (box12112_25_gram897_left.bind (run row12112Orientation.signs 32 0xb172b14242b1b241b42142304296b172645140314321423054ba4296b563b263b372b362b43240314321643042304210b263b37240314321b263b372b3624391b263b3729362653261326032)) = box12112_25_gram898_run0 := by decide +kernel

private def box12112_25_gram898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram898_run0.bind (run row12112Orientation.signs 6 0xb172b14242b1b241b4214230))).map Grid.toRows)
private def box12112_25_gram898_run32 : Option (Grid 12) := box12112_25_gram898_run32Rows.map Grid.ofRows
private theorem box12112_25_gram898_run32_eq : (box12112_25_gram898_run0.bind (run row12112Orientation.signs 6 0xb172b14242b1b241b4214230)) = box12112_25_gram898_run32 := by decide +kernel

private theorem box12112_25_gram898_run : box12112_25_gram897_left.bind (run row12112Orientation.signs 38 0xb172b14242b1b241b42142304296b172645140314321423054ba4296b563b263b372b362b43240314321643042304210b263b37240314321b263b372b3624391b263b3729362653261326032) = box12112_25_gram898_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb172b14242b1b241b42142304296b172645140314321423054ba4296b563b263b372b362b43240314321643042304210b263b37240314321b263b372b3624391b263b3729362653261326032 box12112_25_gram898_run0_eq (box12112_25_gram898_run32_eq)

def box12112_25_gram898 : Tree 12 := .close 38 0xb172b14242b1b241b42142304296b172645140314321423054ba4296b563b263b372b362b43240314321643042304210b263b37240314321b263b372b3624391b263b3729362653261326032
private theorem box12112_25_gram898_checked : box12112_25_gram898.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram897_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram898_run (by decide +kernel)

private def box12112_25_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram897_right.bind (run row12112Orientation.signs 29 0xb241b4214296b172645154bab563b263b372b362b432432142304210b263b372b36240314321b263b3724391b263b372b3629362916265326132))).map Grid.toRows)
private def box12112_25_gram899_run0 : Option (Grid 12) := box12112_25_gram899_run0Rows.map Grid.ofRows
private theorem box12112_25_gram899_run0_eq : (box12112_25_gram897_right.bind (run row12112Orientation.signs 29 0xb241b4214296b172645154bab563b263b372b362b432432142304210b263b372b36240314321b263b3724391b263b372b3629362916265326132)) = box12112_25_gram899_run0 := by decide +kernel

private theorem box12112_25_gram899_run : box12112_25_gram897_right.bind (run row12112Orientation.signs 29 0xb241b4214296b172645154bab563b263b372b362b432432142304210b263b372b36240314321b263b3724391b263b372b3629362916265326132) = box12112_25_gram899_run0 :=
  box12112_25_gram899_run0_eq

def box12112_25_gram899 : Tree 12 := .close 29 0xb241b4214296b172645154bab563b263b372b362b432432142304210b263b372b36240314321b263b3724391b263b372b3629362916265326132
private theorem box12112_25_gram899_checked : box12112_25_gram899.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram897_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram899_run (by decide +kernel)

def box12112_25_gram897 : Tree 12 := .split 16 0xb263b3724210403172854391927175217283b263936291626132513292712130 3 6 (102330846047587) box12112_25_gram898 box12112_25_gram899
private theorem box12112_25_gram897_checked : box12112_25_gram897.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram896_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram897_run box12112_25_gram897_left_eq box12112_25_gram897_right_eq box12112_25_gram898_checked box12112_25_gram899_checked

private def box12112_25_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram896_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram900_run0 : Option (Grid 12) := box12112_25_gram900_run0Rows.map Grid.ofRows
private theorem box12112_25_gram900_run0_eq : (box12112_25_gram896_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram900_run0 := by decide +kernel

private theorem box12112_25_gram900_run : box12112_25_gram896_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram900_run0 :=
  box12112_25_gram900_run0_eq

def box12112_25_gram900 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram900_checked : box12112_25_gram900.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram896_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram900_run (by decide +kernel)

def box12112_25_gram896 : Tree 12 := .split 4 0x5120506365828673 2 3 (92788420506728) box12112_25_gram897 box12112_25_gram900
private theorem box12112_25_gram896_checked : box12112_25_gram896.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram894_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram896_run box12112_25_gram896_left_eq box12112_25_gram896_right_eq box12112_25_gram897_checked box12112_25_gram900_checked

def box12112_25_gram894 : Tree 12 := .split 3 0xb120b0636032 2 8 (-134338315037572) box12112_25_gram895 box12112_25_gram896
private theorem box12112_25_gram894_checked : box12112_25_gram894.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram882_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram894_run box12112_25_gram894_left_eq box12112_25_gram894_right_eq box12112_25_gram895_checked box12112_25_gram896_checked

def box12112_25_gram882 : Tree 12 := .split 0 0x0 3 6 (90524212283026) box12112_25_gram883 box12112_25_gram894
private theorem box12112_25_gram882_checked : box12112_25_gram882.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram868_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram882_run box12112_25_gram882_left_eq box12112_25_gram882_right_eq box12112_25_gram883_checked box12112_25_gram894_checked

def box12112_25_gram868 : Tree 12 := .split 10 0x3210728321303210613021303210425360322130 3 6 (66910944753904) box12112_25_gram869 box12112_25_gram882
theorem box12112_25_gram868_checked : box12112_25_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram624_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram868_run box12112_25_gram868_left_eq box12112_25_gram868_right_eq box12112_25_gram869_checked box12112_25_gram882_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
