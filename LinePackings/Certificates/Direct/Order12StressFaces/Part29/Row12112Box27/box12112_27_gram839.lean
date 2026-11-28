module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram827_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_27_gram839_run0 : Option (Grid 12) := box12112_27_gram839_run0Rows.map Grid.ofRows
private theorem box12112_27_gram839_run0_eq : (box12112_27_gram827_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_27_gram839_run0 := by decide +kernel

private theorem box12112_27_gram839_run : box12112_27_gram827_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_27_gram839_run0 :=
  box12112_27_gram839_run0_eq

private def box12112_27_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram839_run0 0 0 3 6 (91191764884487) false).map Grid.toRows)
private def box12112_27_gram839_left : Option (Grid 12) := box12112_27_gram839_leftRows.map Grid.ofRows
private theorem box12112_27_gram839_left_eq : splitChild? row12112Orientation.signs box12112_27_gram839_run0 0 0 3 6 (91191764884487) false = box12112_27_gram839_left := by decide +kernel

private def box12112_27_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram839_run0 0 0 3 6 (91191764884487) true).map Grid.toRows)
private def box12112_27_gram839_right : Option (Grid 12) := box12112_27_gram839_rightRows.map Grid.ofRows
private theorem box12112_27_gram839_right_eq : splitChild? row12112Orientation.signs box12112_27_gram839_run0 0 0 3 6 (91191764884487) true = box12112_27_gram839_right := by decide +kernel

private def box12112_27_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram839_left.bind (run row12112Orientation.signs 4 0x7683516265326132))).map Grid.toRows)
private def box12112_27_gram840_run0 : Option (Grid 12) := box12112_27_gram840_run0Rows.map Grid.ofRows
private theorem box12112_27_gram840_run0_eq : (box12112_27_gram839_left.bind (run row12112Orientation.signs 4 0x7683516265326132)) = box12112_27_gram840_run0 := by decide +kernel

private theorem box12112_27_gram840_run : box12112_27_gram839_left.bind (run row12112Orientation.signs 4 0x7683516265326132) = box12112_27_gram840_run0 :=
  box12112_27_gram840_run0_eq

private def box12112_27_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram840_run0 0 0 2 8 (-141186272924060) false).map Grid.toRows)
private def box12112_27_gram840_left : Option (Grid 12) := box12112_27_gram840_leftRows.map Grid.ofRows
private theorem box12112_27_gram840_left_eq : splitChild? row12112Orientation.signs box12112_27_gram840_run0 0 0 2 8 (-141186272924060) false = box12112_27_gram840_left := by decide +kernel

private def box12112_27_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram840_run0 0 0 2 8 (-141186272924060) true).map Grid.toRows)
private def box12112_27_gram840_right : Option (Grid 12) := box12112_27_gram840_rightRows.map Grid.ofRows
private theorem box12112_27_gram840_right_eq : splitChild? row12112Orientation.signs box12112_27_gram840_run0 0 0 2 8 (-141186272924060) true = box12112_27_gram840_right := by decide +kernel

private def box12112_27_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram840_left.bind (run row12112Orientation.signs 1 0xb162))).map Grid.toRows)
private def box12112_27_gram841_run0 : Option (Grid 12) := box12112_27_gram841_run0Rows.map Grid.ofRows
private theorem box12112_27_gram841_run0_eq : (box12112_27_gram840_left.bind (run row12112Orientation.signs 1 0xb162)) = box12112_27_gram841_run0 := by decide +kernel

private theorem box12112_27_gram841_run : box12112_27_gram840_left.bind (run row12112Orientation.signs 1 0xb162) = box12112_27_gram841_run0 :=
  box12112_27_gram841_run0_eq

private def box12112_27_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram841_run0 0 0 2 3 (65374326170382) false).map Grid.toRows)
private def box12112_27_gram841_left : Option (Grid 12) := box12112_27_gram841_leftRows.map Grid.ofRows
private theorem box12112_27_gram841_left_eq : splitChild? row12112Orientation.signs box12112_27_gram841_run0 0 0 2 3 (65374326170382) false = box12112_27_gram841_left := by decide +kernel

private def box12112_27_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram841_run0 0 0 2 3 (65374326170382) true).map Grid.toRows)
private def box12112_27_gram841_right : Option (Grid 12) := box12112_27_gram841_rightRows.map Grid.ofRows
private theorem box12112_27_gram841_right_eq : splitChild? row12112Orientation.signs box12112_27_gram841_run0 0 0 2 3 (65374326170382) true = box12112_27_gram841_right := by decide +kernel

private def box12112_27_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram841_left.bind (run row12112Orientation.signs 4 0x7521728351322130))).map Grid.toRows)
private def box12112_27_gram842_run0 : Option (Grid 12) := box12112_27_gram842_run0Rows.map Grid.ofRows
private theorem box12112_27_gram842_run0_eq : (box12112_27_gram841_left.bind (run row12112Orientation.signs 4 0x7521728351322130)) = box12112_27_gram842_run0 := by decide +kernel

private theorem box12112_27_gram842_run : box12112_27_gram841_left.bind (run row12112Orientation.signs 4 0x7521728351322130) = box12112_27_gram842_run0 :=
  box12112_27_gram842_run0_eq

private def box12112_27_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram842_run0 0 0 3 6 (79414942789378) false).map Grid.toRows)
private def box12112_27_gram842_left : Option (Grid 12) := box12112_27_gram842_leftRows.map Grid.ofRows
private theorem box12112_27_gram842_left_eq : splitChild? row12112Orientation.signs box12112_27_gram842_run0 0 0 3 6 (79414942789378) false = box12112_27_gram842_left := by decide +kernel

private def box12112_27_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram842_run0 0 0 3 6 (79414942789378) true).map Grid.toRows)
private def box12112_27_gram842_right : Option (Grid 12) := box12112_27_gram842_rightRows.map Grid.ofRows
private theorem box12112_27_gram842_right_eq : splitChild? row12112Orientation.signs box12112_27_gram842_run0 0 0 3 6 (79414942789378) true = box12112_27_gram842_right := by decide +kernel

private theorem box12112_27_gram843_run : box12112_27_gram842_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram842_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram842_left

private def box12112_27_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram842_left 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram843_left : Option (Grid 12) := box12112_27_gram843_leftRows.map Grid.ofRows
private theorem box12112_27_gram843_left_eq : splitChild? row12112Orientation.signs box12112_27_gram842_left 0 0 2 8 (-152481891742646) false = box12112_27_gram843_left := by decide +kernel

private def box12112_27_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram842_left 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram843_right : Option (Grid 12) := box12112_27_gram843_rightRows.map Grid.ofRows
private theorem box12112_27_gram843_right_eq : splitChild? row12112Orientation.signs box12112_27_gram842_left 0 0 2 8 (-152481891742646) true = box12112_27_gram843_right := by decide +kernel

private def box12112_27_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram843_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram844_run0 : Option (Grid 12) := box12112_27_gram844_run0Rows.map Grid.ofRows
private theorem box12112_27_gram844_run0_eq : (box12112_27_gram843_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram844_run0 := by decide +kernel

private theorem box12112_27_gram844_run : box12112_27_gram843_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram844_run0 :=
  box12112_27_gram844_run0_eq

def box12112_27_gram844 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram844_checked : box12112_27_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram843_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram844_run (by decide +kernel)

private def box12112_27_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram843_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_27_gram845_run0 : Option (Grid 12) := box12112_27_gram845_run0Rows.map Grid.ofRows
private theorem box12112_27_gram845_run0_eq : (box12112_27_gram843_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2637285)) = box12112_27_gram845_run0 := by decide +kernel

private theorem box12112_27_gram845_run : box12112_27_gram843_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2637285) = box12112_27_gram845_run0 :=
  box12112_27_gram845_run0_eq

private def box12112_27_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram845_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram845_left : Option (Grid 12) := box12112_27_gram845_leftRows.map Grid.ofRows
private theorem box12112_27_gram845_left_eq : splitChild? row12112Orientation.signs box12112_27_gram845_run0 0 0 2 3 (59183619265019) false = box12112_27_gram845_left := by decide +kernel

private def box12112_27_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram845_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram845_right : Option (Grid 12) := box12112_27_gram845_rightRows.map Grid.ofRows
private theorem box12112_27_gram845_right_eq : splitChild? row12112Orientation.signs box12112_27_gram845_run0 0 0 2 3 (59183619265019) true = box12112_27_gram845_right := by decide +kernel

private def box12112_27_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram845_left.bind (run row12112Orientation.signs 12 0x51bab1a5a194b563538291626532b1326132513292712130))).map Grid.toRows)
private def box12112_27_gram846_run0 : Option (Grid 12) := box12112_27_gram846_run0Rows.map Grid.ofRows
private theorem box12112_27_gram846_run0_eq : (box12112_27_gram845_left.bind (run row12112Orientation.signs 12 0x51bab1a5a194b563538291626532b1326132513292712130)) = box12112_27_gram846_run0 := by decide +kernel

private theorem box12112_27_gram846_run : box12112_27_gram845_left.bind (run row12112Orientation.signs 12 0x51bab1a5a194b563538291626532b1326132513292712130) = box12112_27_gram846_run0 :=
  box12112_27_gram846_run0_eq

def box12112_27_gram846 : Tree 12 := .close 12 0x51bab1a5a194b563538291626532b1326132513292712130
private theorem box12112_27_gram846_checked : box12112_27_gram846.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram845_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram846_run (by decide +kernel)

private def box12112_27_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram845_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram847_run0 : Option (Grid 12) := box12112_27_gram847_run0Rows.map Grid.ofRows
private theorem box12112_27_gram847_run0_eq : (box12112_27_gram845_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram847_run0 := by decide +kernel

private theorem box12112_27_gram847_run : box12112_27_gram845_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram847_run0 :=
  box12112_27_gram847_run0_eq

def box12112_27_gram847 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram847_checked : box12112_27_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram845_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram847_run (by decide +kernel)

def box12112_27_gram845 : Tree 12 := .split 10 0xb263b372b263b372b263b372b263b372b2637285 2 3 (59183619265019) box12112_27_gram846 box12112_27_gram847
private theorem box12112_27_gram845_checked : box12112_27_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram843_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram845_run box12112_27_gram845_left_eq box12112_27_gram845_right_eq box12112_27_gram846_checked box12112_27_gram847_checked

def box12112_27_gram843 : Tree 12 := .split 0 0x0 2 8 (-152481891742646) box12112_27_gram844 box12112_27_gram845
private theorem box12112_27_gram843_checked : box12112_27_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram842_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram843_run box12112_27_gram843_left_eq box12112_27_gram843_right_eq box12112_27_gram844_checked box12112_27_gram845_checked

private def box12112_27_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram842_right.bind (run row12112Orientation.signs 10 0xb263b372b3624210b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_27_gram848_run0 : Option (Grid 12) := box12112_27_gram848_run0Rows.map Grid.ofRows
private theorem box12112_27_gram848_run0_eq : (box12112_27_gram842_right.bind (run row12112Orientation.signs 10 0xb263b372b3624210b263b372b263b3727285b263)) = box12112_27_gram848_run0 := by decide +kernel

private theorem box12112_27_gram848_run : box12112_27_gram842_right.bind (run row12112Orientation.signs 10 0xb263b372b3624210b263b372b263b3727285b263) = box12112_27_gram848_run0 :=
  box12112_27_gram848_run0_eq

private def box12112_27_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram848_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram848_left : Option (Grid 12) := box12112_27_gram848_leftRows.map Grid.ofRows
private theorem box12112_27_gram848_left_eq : splitChild? row12112Orientation.signs box12112_27_gram848_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram848_left := by decide +kernel

private def box12112_27_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram848_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram848_right : Option (Grid 12) := box12112_27_gram848_rightRows.map Grid.ofRows
private theorem box12112_27_gram848_right_eq : splitChild? row12112Orientation.signs box12112_27_gram848_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram848_right := by decide +kernel

private def box12112_27_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram848_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram849_run0 : Option (Grid 12) := box12112_27_gram849_run0Rows.map Grid.ofRows
private theorem box12112_27_gram849_run0_eq : (box12112_27_gram848_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram849_run0 := by decide +kernel

private theorem box12112_27_gram849_run : box12112_27_gram848_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram849_run0 :=
  box12112_27_gram849_run0_eq

def box12112_27_gram849 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram849_checked : box12112_27_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram848_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram849_run (by decide +kernel)

private def box12112_27_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram848_right.bind (run row12112Orientation.signs 28 0xb1a4a152b432432142a54391a2b8a8b5a194b873b563b263b372b172917293626532b1327132927172857183b2635382b372b36281528132))).map Grid.toRows)
private def box12112_27_gram850_run0 : Option (Grid 12) := box12112_27_gram850_run0Rows.map Grid.ofRows
private theorem box12112_27_gram850_run0_eq : (box12112_27_gram848_right.bind (run row12112Orientation.signs 28 0xb1a4a152b432432142a54391a2b8a8b5a194b873b563b263b372b172917293626532b1327132927172857183b2635382b372b36281528132)) = box12112_27_gram850_run0 := by decide +kernel

private theorem box12112_27_gram850_run : box12112_27_gram848_right.bind (run row12112Orientation.signs 28 0xb1a4a152b432432142a54391a2b8a8b5a194b873b563b263b372b172917293626532b1327132927172857183b2635382b372b36281528132) = box12112_27_gram850_run0 :=
  box12112_27_gram850_run0_eq

def box12112_27_gram850 : Tree 12 := .close 28 0xb1a4a152b432432142a54391a2b8a8b5a194b873b563b263b372b172917293626532b1327132927172857183b2635382b372b36281528132
private theorem box12112_27_gram850_checked : box12112_27_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram848_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram850_run (by decide +kernel)

def box12112_27_gram848 : Tree 12 := .split 10 0xb263b372b3624210b263b372b263b3727285b263 2 8 (-152481891742646) box12112_27_gram849 box12112_27_gram850
private theorem box12112_27_gram848_checked : box12112_27_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram842_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram848_run box12112_27_gram848_left_eq box12112_27_gram848_right_eq box12112_27_gram849_checked box12112_27_gram850_checked

def box12112_27_gram842 : Tree 12 := .split 4 0x7521728351322130 3 6 (79414942789378) box12112_27_gram843 box12112_27_gram848
private theorem box12112_27_gram842_checked : box12112_27_gram842.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram841_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram842_run box12112_27_gram842_left_eq box12112_27_gram842_right_eq box12112_27_gram843_checked box12112_27_gram848_checked

private def box12112_27_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram841_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram851_run0 : Option (Grid 12) := box12112_27_gram851_run0Rows.map Grid.ofRows
private theorem box12112_27_gram851_run0_eq : (box12112_27_gram841_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram851_run0 := by decide +kernel

private theorem box12112_27_gram851_run : box12112_27_gram841_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram851_run0 :=
  box12112_27_gram851_run0_eq

def box12112_27_gram851 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram851_checked : box12112_27_gram851.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram841_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram851_run (by decide +kernel)

def box12112_27_gram841 : Tree 12 := .split 1 0xb162 2 3 (65374326170382) box12112_27_gram842 box12112_27_gram851
private theorem box12112_27_gram841_checked : box12112_27_gram841.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram840_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram841_run box12112_27_gram841_left_eq box12112_27_gram841_right_eq box12112_27_gram842_checked box12112_27_gram851_checked

private theorem box12112_27_gram852_run : box12112_27_gram840_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram840_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram840_right

private def box12112_27_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram840_right 0 0 2 3 (65374326170382) false).map Grid.toRows)
private def box12112_27_gram852_left : Option (Grid 12) := box12112_27_gram852_leftRows.map Grid.ofRows
private theorem box12112_27_gram852_left_eq : splitChild? row12112Orientation.signs box12112_27_gram840_right 0 0 2 3 (65374326170382) false = box12112_27_gram852_left := by decide +kernel

private def box12112_27_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram840_right 0 0 2 3 (65374326170382) true).map Grid.toRows)
private def box12112_27_gram852_right : Option (Grid 12) := box12112_27_gram852_rightRows.map Grid.ofRows
private theorem box12112_27_gram852_right_eq : splitChild? row12112Orientation.signs box12112_27_gram840_right 0 0 2 3 (65374326170382) true = box12112_27_gram852_right := by decide +kernel

private def box12112_27_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram852_left.bind (run row12112Orientation.signs 13 0xb263b3729271b263b372728572837563b263b162653251322130))).map Grid.toRows)
private def box12112_27_gram853_run0 : Option (Grid 12) := box12112_27_gram853_run0Rows.map Grid.ofRows
private theorem box12112_27_gram853_run0_eq : (box12112_27_gram852_left.bind (run row12112Orientation.signs 13 0xb263b3729271b263b372728572837563b263b162653251322130)) = box12112_27_gram853_run0 := by decide +kernel

private theorem box12112_27_gram853_run : box12112_27_gram852_left.bind (run row12112Orientation.signs 13 0xb263b3729271b263b372728572837563b263b162653251322130) = box12112_27_gram853_run0 :=
  box12112_27_gram853_run0_eq

private def box12112_27_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram853_run0 0 0 3 6 (79414942789378) false).map Grid.toRows)
private def box12112_27_gram853_left : Option (Grid 12) := box12112_27_gram853_leftRows.map Grid.ofRows
private theorem box12112_27_gram853_left_eq : splitChild? row12112Orientation.signs box12112_27_gram853_run0 0 0 3 6 (79414942789378) false = box12112_27_gram853_left := by decide +kernel

private def box12112_27_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram853_run0 0 0 3 6 (79414942789378) true).map Grid.toRows)
private def box12112_27_gram853_right : Option (Grid 12) := box12112_27_gram853_rightRows.map Grid.ofRows
private theorem box12112_27_gram853_right_eq : splitChild? row12112Orientation.signs box12112_27_gram853_run0 0 0 3 6 (79414942789378) true = box12112_27_gram853_right := by decide +kernel

private def box12112_27_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram853_left.bind (run row12112Orientation.signs 6 0x75637263a194768391626132))).map Grid.toRows)
private def box12112_27_gram854_run0 : Option (Grid 12) := box12112_27_gram854_run0Rows.map Grid.ofRows
private theorem box12112_27_gram854_run0_eq : (box12112_27_gram853_left.bind (run row12112Orientation.signs 6 0x75637263a194768391626132)) = box12112_27_gram854_run0 := by decide +kernel

private theorem box12112_27_gram854_run : box12112_27_gram853_left.bind (run row12112Orientation.signs 6 0x75637263a194768391626132) = box12112_27_gram854_run0 :=
  box12112_27_gram854_run0_eq

private def box12112_27_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram854_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram854_left : Option (Grid 12) := box12112_27_gram854_leftRows.map Grid.ofRows
private theorem box12112_27_gram854_left_eq : splitChild? row12112Orientation.signs box12112_27_gram854_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram854_left := by decide +kernel

private def box12112_27_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram854_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram854_right : Option (Grid 12) := box12112_27_gram854_rightRows.map Grid.ofRows
private theorem box12112_27_gram854_right_eq : splitChild? row12112Orientation.signs box12112_27_gram854_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram854_right := by decide +kernel

private def box12112_27_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram854_left.bind (run row12112Orientation.signs 9 0xb263b372b362b263b37272857283b263b372))).map Grid.toRows)
private def box12112_27_gram855_run0 : Option (Grid 12) := box12112_27_gram855_run0Rows.map Grid.ofRows
private theorem box12112_27_gram855_run0_eq : (box12112_27_gram854_left.bind (run row12112Orientation.signs 9 0xb263b372b362b263b37272857283b263b372)) = box12112_27_gram855_run0 := by decide +kernel

private theorem box12112_27_gram855_run : box12112_27_gram854_left.bind (run row12112Orientation.signs 9 0xb263b372b362b263b37272857283b263b372) = box12112_27_gram855_run0 :=
  box12112_27_gram855_run0_eq

private def box12112_27_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram855_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram855_left : Option (Grid 12) := box12112_27_gram855_leftRows.map Grid.ofRows
private theorem box12112_27_gram855_left_eq : splitChild? row12112Orientation.signs box12112_27_gram855_run0 0 0 2 3 (59183619265019) false = box12112_27_gram855_left := by decide +kernel

private def box12112_27_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram855_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram855_right : Option (Grid 12) := box12112_27_gram855_rightRows.map Grid.ofRows
private theorem box12112_27_gram855_right_eq : splitChild? row12112Orientation.signs box12112_27_gram855_run0 0 0 2 3 (59183619265019) true = box12112_27_gram855_right := by decide +kernel

private def box12112_27_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram855_left.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563b37291626532b132613251322130))).map Grid.toRows)
private def box12112_27_gram856_run0 : Option (Grid 12) := box12112_27_gram856_run0Rows.map Grid.ofRows
private theorem box12112_27_gram856_run0_eq : (box12112_27_gram855_left.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563b37291626532b132613251322130)) = box12112_27_gram856_run0 := by decide +kernel

private theorem box12112_27_gram856_run : box12112_27_gram855_left.bind (run row12112Orientation.signs 11 0x51bab1a5a194b563b37291626532b132613251322130) = box12112_27_gram856_run0 :=
  box12112_27_gram856_run0_eq

def box12112_27_gram856 : Tree 12 := .close 11 0x51bab1a5a194b563b37291626532b132613251322130
private theorem box12112_27_gram856_checked : box12112_27_gram856.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram855_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram856_run (by decide +kernel)

private def box12112_27_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram855_right.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a194b56391626532b132613251322130))).map Grid.toRows)
private def box12112_27_gram857_run0 : Option (Grid 12) := box12112_27_gram857_run0Rows.map Grid.ofRows
private theorem box12112_27_gram857_run0_eq : (box12112_27_gram855_right.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a194b56391626532b132613251322130)) = box12112_27_gram857_run0 := by decide +kernel

private theorem box12112_27_gram857_run : box12112_27_gram855_right.bind (run row12112Orientation.signs 14 0xb1a2a152a2b1a25151bab1a5a194b56391626532b132613251322130) = box12112_27_gram857_run0 :=
  box12112_27_gram857_run0_eq

def box12112_27_gram857 : Tree 12 := .close 14 0xb1a2a152a2b1a25151bab1a5a194b56391626532b132613251322130
private theorem box12112_27_gram857_checked : box12112_27_gram857.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram855_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram857_run (by decide +kernel)

def box12112_27_gram855 : Tree 12 := .split 9 0xb263b372b362b263b37272857283b263b372 2 3 (59183619265019) box12112_27_gram856 box12112_27_gram857
private theorem box12112_27_gram855_checked : box12112_27_gram855.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram854_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram855_run box12112_27_gram855_left_eq box12112_27_gram855_right_eq box12112_27_gram856_checked box12112_27_gram857_checked

private def box12112_27_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram854_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132513242b14391425151baa2b893b65496b98695865386b863b563b372b3629362a1528632b132a2b8a8b58673b863b563b263b3727632653251327283b2635382b372))).map Grid.toRows)
private def box12112_27_gram858_run0 : Option (Grid 12) := box12112_27_gram858_run0Rows.map Grid.ofRows
private theorem box12112_27_gram858_run0_eq : (box12112_27_gram854_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132513242b14391425151baa2b893b65496b98695865386b863b563b372b3629362a1528632b132a2b8a8b58673b863b563b263b3727632653251327283b2635382b372)) = box12112_27_gram858_run0 := by decide +kernel

private def box12112_27_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram858_run0.bind (run row12112Orientation.signs 5 0xb1a4a152b432b1325132))).map Grid.toRows)
private def box12112_27_gram858_run32 : Option (Grid 12) := box12112_27_gram858_run32Rows.map Grid.ofRows
private theorem box12112_27_gram858_run32_eq : (box12112_27_gram858_run0.bind (run row12112Orientation.signs 5 0xb1a4a152b432b1325132)) = box12112_27_gram858_run32 := by decide +kernel

private theorem box12112_27_gram858_run : box12112_27_gram854_right.bind (run row12112Orientation.signs 37 0xb1a4a152b432b132513242b14391425151baa2b893b65496b98695865386b863b563b372b3629362a1528632b132a2b8a8b58673b863b563b263b3727632653251327283b2635382b372) = box12112_27_gram858_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a4a152b432b132513242b14391425151baa2b893b65496b98695865386b863b563b372b3629362a1528632b132a2b8a8b58673b863b563b263b3727632653251327283b2635382b372 box12112_27_gram858_run0_eq (box12112_27_gram858_run32_eq)

def box12112_27_gram858 : Tree 12 := .close 37 0xb1a4a152b432b132513242b14391425151baa2b893b65496b98695865386b863b563b372b3629362a1528632b132a2b8a8b58673b863b563b263b3727632653251327283b2635382b372
private theorem box12112_27_gram858_checked : box12112_27_gram858.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram854_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram858_run (by decide +kernel)

def box12112_27_gram854 : Tree 12 := .split 6 0x75637263a194768391626132 2 8 (-129890654105475) box12112_27_gram855 box12112_27_gram858
private theorem box12112_27_gram854_checked : box12112_27_gram854.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram853_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram854_run box12112_27_gram854_left_eq box12112_27_gram854_right_eq box12112_27_gram855_checked box12112_27_gram858_checked

private def box12112_27_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram853_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132432142a543914210a2b893b6a8b5b873b563b263b372b36293629271b9807285b8737563b2637263b063b372b3627285a19476837563b2637263b372b3629162b0629062653261326032))).map Grid.toRows)
private def box12112_27_gram859_run0 : Option (Grid 12) := box12112_27_gram859_run0Rows.map Grid.ofRows
private theorem box12112_27_gram859_run0_eq : (box12112_27_gram853_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132432142a543914210a2b893b6a8b5b873b563b263b372b36293629271b9807285b8737563b2637263b063b372b3627285a19476837563b2637263b372b3629162b0629062653261326032)) = box12112_27_gram859_run0 := by decide +kernel

private def box12112_27_gram859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram859_run0.bind (run row12112Orientation.signs 9 0xb1a4a152b432b132432142a543914210a2b8))).map Grid.toRows)
private def box12112_27_gram859_run32 : Option (Grid 12) := box12112_27_gram859_run32Rows.map Grid.ofRows
private theorem box12112_27_gram859_run32_eq : (box12112_27_gram859_run0.bind (run row12112Orientation.signs 9 0xb1a4a152b432b132432142a543914210a2b8)) = box12112_27_gram859_run32 := by decide +kernel

private theorem box12112_27_gram859_run : box12112_27_gram853_right.bind (run row12112Orientation.signs 41 0xb1a4a152b432b132432142a543914210a2b893b6a8b5b873b563b263b372b36293629271b9807285b8737563b2637263b063b372b3627285a19476837563b2637263b372b3629162b0629062653261326032) = box12112_27_gram859_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb1a4a152b432b132432142a543914210a2b893b6a8b5b873b563b263b372b36293629271b9807285b8737563b2637263b063b372b3627285a19476837563b2637263b372b3629162b0629062653261326032 box12112_27_gram859_run0_eq (box12112_27_gram859_run32_eq)

def box12112_27_gram859 : Tree 12 := .close 41 0xb1a4a152b432b132432142a543914210a2b893b6a8b5b873b563b263b372b36293629271b9807285b8737563b2637263b063b372b3627285a19476837563b2637263b372b3629162b0629062653261326032
private theorem box12112_27_gram859_checked : box12112_27_gram859.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram853_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram859_run (by decide +kernel)

def box12112_27_gram853 : Tree 12 := .split 13 0xb263b3729271b263b372728572837563b263b162653251322130 3 6 (79414942789378) box12112_27_gram854 box12112_27_gram859
private theorem box12112_27_gram853_checked : box12112_27_gram853.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram852_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram853_run box12112_27_gram853_left_eq box12112_27_gram853_right_eq box12112_27_gram854_checked box12112_27_gram859_checked

private def box12112_27_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram852_right.bind (run row12112Orientation.signs 11 0x92717521b160728572837563b0634253513260322130))).map Grid.toRows)
private def box12112_27_gram860_run0 : Option (Grid 12) := box12112_27_gram860_run0Rows.map Grid.ofRows
private theorem box12112_27_gram860_run0_eq : (box12112_27_gram852_right.bind (run row12112Orientation.signs 11 0x92717521b160728572837563b0634253513260322130)) = box12112_27_gram860_run0 := by decide +kernel

private theorem box12112_27_gram860_run : box12112_27_gram852_right.bind (run row12112Orientation.signs 11 0x92717521b160728572837563b0634253513260322130) = box12112_27_gram860_run0 :=
  box12112_27_gram860_run0_eq

private def box12112_27_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram860_run0 0 0 3 6 (79414942789378) false).map Grid.toRows)
private def box12112_27_gram860_left : Option (Grid 12) := box12112_27_gram860_leftRows.map Grid.ofRows
private theorem box12112_27_gram860_left_eq : splitChild? row12112Orientation.signs box12112_27_gram860_run0 0 0 3 6 (79414942789378) false = box12112_27_gram860_left := by decide +kernel

private def box12112_27_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram860_run0 0 0 3 6 (79414942789378) true).map Grid.toRows)
private def box12112_27_gram860_right : Option (Grid 12) := box12112_27_gram860_rightRows.map Grid.ofRows
private theorem box12112_27_gram860_right_eq : splitChild? row12112Orientation.signs box12112_27_gram860_run0 0 0 3 6 (79414942789378) true = box12112_27_gram860_right := by decide +kernel

private def box12112_27_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram860_left.bind (run row12112Orientation.signs 2 0x91626132))).map Grid.toRows)
private def box12112_27_gram861_run0 : Option (Grid 12) := box12112_27_gram861_run0Rows.map Grid.ofRows
private theorem box12112_27_gram861_run0_eq : (box12112_27_gram860_left.bind (run row12112Orientation.signs 2 0x91626132)) = box12112_27_gram861_run0 := by decide +kernel

private theorem box12112_27_gram861_run : box12112_27_gram860_left.bind (run row12112Orientation.signs 2 0x91626132) = box12112_27_gram861_run0 :=
  box12112_27_gram861_run0_eq

private def box12112_27_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram861_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram861_left : Option (Grid 12) := box12112_27_gram861_leftRows.map Grid.ofRows
private theorem box12112_27_gram861_left_eq : splitChild? row12112Orientation.signs box12112_27_gram861_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram861_left := by decide +kernel

private def box12112_27_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram861_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram861_right : Option (Grid 12) := box12112_27_gram861_rightRows.map Grid.ofRows
private theorem box12112_27_gram861_right_eq : splitChild? row12112Orientation.signs box12112_27_gram861_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram861_right := by decide +kernel

private def box12112_27_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram861_left.bind (run row12112Orientation.signs 13 0x4031b263b3724391b263b37293629271b263b37272857283b263))).map Grid.toRows)
private def box12112_27_gram862_run0 : Option (Grid 12) := box12112_27_gram862_run0Rows.map Grid.ofRows
private theorem box12112_27_gram862_run0_eq : (box12112_27_gram861_left.bind (run row12112Orientation.signs 13 0x4031b263b3724391b263b37293629271b263b37272857283b263)) = box12112_27_gram862_run0 := by decide +kernel

private theorem box12112_27_gram862_run : box12112_27_gram861_left.bind (run row12112Orientation.signs 13 0x4031b263b3724391b263b37293629271b263b37272857283b263) = box12112_27_gram862_run0 :=
  box12112_27_gram862_run0_eq

private def box12112_27_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram862_run0 0 0 2 3 (71565033075745) false).map Grid.toRows)
private def box12112_27_gram862_left : Option (Grid 12) := box12112_27_gram862_leftRows.map Grid.ofRows
private theorem box12112_27_gram862_left_eq : splitChild? row12112Orientation.signs box12112_27_gram862_run0 0 0 2 3 (71565033075745) false = box12112_27_gram862_left := by decide +kernel

private def box12112_27_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram862_run0 0 0 2 3 (71565033075745) true).map Grid.toRows)
private def box12112_27_gram862_right : Option (Grid 12) := box12112_27_gram862_rightRows.map Grid.ofRows
private theorem box12112_27_gram862_right_eq : splitChild? row12112Orientation.signs box12112_27_gram862_run0 0 0 2 3 (71565033075745) true = box12112_27_gram862_right := by decide +kernel

private def box12112_27_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram862_left.bind (run row12112Orientation.signs 25 0xb1a4b172a152b432a2b143214210b1a5a1947183b563b263425353825182b372b17291628152653281327132613251322130))).map Grid.toRows)
private def box12112_27_gram863_run0 : Option (Grid 12) := box12112_27_gram863_run0Rows.map Grid.ofRows
private theorem box12112_27_gram863_run0_eq : (box12112_27_gram862_left.bind (run row12112Orientation.signs 25 0xb1a4b172a152b432a2b143214210b1a5a1947183b563b263425353825182b372b17291628152653281327132613251322130)) = box12112_27_gram863_run0 := by decide +kernel

private theorem box12112_27_gram863_run : box12112_27_gram862_left.bind (run row12112Orientation.signs 25 0xb1a4b172a152b432a2b143214210b1a5a1947183b563b263425353825182b372b17291628152653281327132613251322130) = box12112_27_gram863_run0 :=
  box12112_27_gram863_run0_eq

def box12112_27_gram863 : Tree 12 := .close 25 0xb1a4b172a152b432a2b143214210b1a5a1947183b563b263425353825182b372b17291628152653281327132613251322130
private theorem box12112_27_gram863_checked : box12112_27_gram863.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram862_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram863_run (by decide +kernel)

private def box12112_27_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram862_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram864_run0 : Option (Grid 12) := box12112_27_gram864_run0Rows.map Grid.ofRows
private theorem box12112_27_gram864_run0_eq : (box12112_27_gram862_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram864_run0 := by decide +kernel

private theorem box12112_27_gram864_run : box12112_27_gram862_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram864_run0 :=
  box12112_27_gram864_run0_eq

def box12112_27_gram864 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram864_checked : box12112_27_gram864.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram862_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram864_run (by decide +kernel)

def box12112_27_gram862 : Tree 12 := .split 13 0x4031b263b3724391b263b37293629271b263b37272857283b263 2 3 (71565033075745) box12112_27_gram863 box12112_27_gram864
private theorem box12112_27_gram862_checked : box12112_27_gram862.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram861_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram862_run box12112_27_gram862_left_eq box12112_27_gram862_right_eq box12112_27_gram863_checked box12112_27_gram864_checked

private def box12112_27_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram861_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3727285b263b372752172857183b26381528132))).map Grid.toRows)
private def box12112_27_gram865_run0 : Option (Grid 12) := box12112_27_gram865_run0Rows.map Grid.ofRows
private theorem box12112_27_gram865_run0_eq : (box12112_27_gram861_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3727285b263b372752172857183b26381528132)) = box12112_27_gram865_run0 := by decide +kernel

private theorem box12112_27_gram865_run : box12112_27_gram861_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3727285b263b372752172857183b26381528132) = box12112_27_gram865_run0 :=
  box12112_27_gram865_run0_eq

private def box12112_27_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram865_run0 0 0 2 3 (71565033075745) false).map Grid.toRows)
private def box12112_27_gram865_left : Option (Grid 12) := box12112_27_gram865_leftRows.map Grid.ofRows
private theorem box12112_27_gram865_left_eq : splitChild? row12112Orientation.signs box12112_27_gram865_run0 0 0 2 3 (71565033075745) false = box12112_27_gram865_left := by decide +kernel

private def box12112_27_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram865_run0 0 0 2 3 (71565033075745) true).map Grid.toRows)
private def box12112_27_gram865_right : Option (Grid 12) := box12112_27_gram865_rightRows.map Grid.ofRows
private theorem box12112_27_gram865_right_eq : splitChild? row12112Orientation.signs box12112_27_gram865_run0 0 0 2 3 (71565033075745) true = box12112_27_gram865_right := by decide +kernel

private def box12112_27_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram865_left.bind (run row12112Orientation.signs 32 0xb1a2a152b142b432b132a2b142b14351a251425154ba51bab1a4a194b563b263a982b372a152b432b132a2b143919261a2514210b1a5a1947283b563b263b372936291626532b1326132513292712130))).map Grid.toRows)
private def box12112_27_gram866_run0 : Option (Grid 12) := box12112_27_gram866_run0Rows.map Grid.ofRows
private theorem box12112_27_gram866_run0_eq : (box12112_27_gram865_left.bind (run row12112Orientation.signs 32 0xb1a2a152b142b432b132a2b142b14351a251425154ba51bab1a4a194b563b263a982b372a152b432b132a2b143919261a2514210b1a5a1947283b563b263b372936291626532b1326132513292712130)) = box12112_27_gram866_run0 := by decide +kernel

private def box12112_27_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram866_run0.bind (run row12112Orientation.signs 8 0xb1a2a152b142b432b132a2b142b14351))).map Grid.toRows)
private def box12112_27_gram866_run32 : Option (Grid 12) := box12112_27_gram866_run32Rows.map Grid.ofRows
private theorem box12112_27_gram866_run32_eq : (box12112_27_gram866_run0.bind (run row12112Orientation.signs 8 0xb1a2a152b142b432b132a2b142b14351)) = box12112_27_gram866_run32 := by decide +kernel

private theorem box12112_27_gram866_run : box12112_27_gram865_left.bind (run row12112Orientation.signs 40 0xb1a2a152b142b432b132a2b142b14351a251425154ba51bab1a4a194b563b263a982b372a152b432b132a2b143919261a2514210b1a5a1947283b563b263b372936291626532b1326132513292712130) = box12112_27_gram866_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a2a152b142b432b132a2b142b14351a251425154ba51bab1a4a194b563b263a982b372a152b432b132a2b143919261a2514210b1a5a1947283b563b263b372936291626532b1326132513292712130 box12112_27_gram866_run0_eq (box12112_27_gram866_run32_eq)

def box12112_27_gram866 : Tree 12 := .close 40 0xb1a2a152b142b432b132a2b142b14351a251425154ba51bab1a4a194b563b263a982b372a152b432b132a2b143919261a2514210b1a5a1947283b563b263b372936291626532b1326132513292712130
private theorem box12112_27_gram866_checked : box12112_27_gram866.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram865_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram866_run (by decide +kernel)

private def box12112_27_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram865_right.bind (run row12112Orientation.signs 28 0xb241b4214296b263b43264514251432154bab563b372b172b4324391421072837183b2634253936291628152653281326132513292712130))).map Grid.toRows)
private def box12112_27_gram867_run0 : Option (Grid 12) := box12112_27_gram867_run0Rows.map Grid.ofRows
private theorem box12112_27_gram867_run0_eq : (box12112_27_gram865_right.bind (run row12112Orientation.signs 28 0xb241b4214296b263b43264514251432154bab563b372b172b4324391421072837183b2634253936291628152653281326132513292712130)) = box12112_27_gram867_run0 := by decide +kernel

private theorem box12112_27_gram867_run : box12112_27_gram865_right.bind (run row12112Orientation.signs 28 0xb241b4214296b263b43264514251432154bab563b372b172b4324391421072837183b2634253936291628152653281326132513292712130) = box12112_27_gram867_run0 :=
  box12112_27_gram867_run0_eq

def box12112_27_gram867 : Tree 12 := .close 28 0xb241b4214296b263b43264514251432154bab563b372b172b4324391421072837183b2634253936291628152653281326132513292712130
private theorem box12112_27_gram867_checked : box12112_27_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram865_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram867_run (by decide +kernel)

def box12112_27_gram865 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b3727285b263b372752172857183b26381528132 2 3 (71565033075745) box12112_27_gram866 box12112_27_gram867
private theorem box12112_27_gram865_checked : box12112_27_gram865.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram861_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram865_run box12112_27_gram865_left_eq box12112_27_gram865_right_eq box12112_27_gram866_checked box12112_27_gram867_checked

def box12112_27_gram861 : Tree 12 := .split 2 0x91626132 2 8 (-129890654105475) box12112_27_gram862 box12112_27_gram865
private theorem box12112_27_gram861_checked : box12112_27_gram861.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram860_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram861_run box12112_27_gram861_left_eq box12112_27_gram861_right_eq box12112_27_gram862_checked box12112_27_gram865_checked

private def box12112_27_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram860_right.bind (run row12112Orientation.signs 2 0x91626132))).map Grid.toRows)
private def box12112_27_gram868_run0 : Option (Grid 12) := box12112_27_gram868_run0Rows.map Grid.ofRows
private theorem box12112_27_gram868_run0_eq : (box12112_27_gram860_right.bind (run row12112Orientation.signs 2 0x91626132)) = box12112_27_gram868_run0 := by decide +kernel

private theorem box12112_27_gram868_run : box12112_27_gram860_right.bind (run row12112Orientation.signs 2 0x91626132) = box12112_27_gram868_run0 :=
  box12112_27_gram868_run0_eq

private def box12112_27_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram868_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram868_left : Option (Grid 12) := box12112_27_gram868_leftRows.map Grid.ofRows
private theorem box12112_27_gram868_left_eq : splitChild? row12112Orientation.signs box12112_27_gram868_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram868_left := by decide +kernel

private def box12112_27_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram868_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram868_right : Option (Grid 12) := box12112_27_gram868_rightRows.map Grid.ofRows
private theorem box12112_27_gram868_right_eq : splitChild? row12112Orientation.signs box12112_27_gram868_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram868_right := by decide +kernel

private def box12112_27_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram868_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372439172857283b2639362))).map Grid.toRows)
private def box12112_27_gram869_run0 : Option (Grid 12) := box12112_27_gram869_run0Rows.map Grid.ofRows
private theorem box12112_27_gram869_run0_eq : (box12112_27_gram868_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372439172857283b2639362)) = box12112_27_gram869_run0 := by decide +kernel

private theorem box12112_27_gram869_run : box12112_27_gram868_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372439172857283b2639362) = box12112_27_gram869_run0 :=
  box12112_27_gram869_run0_eq

private def box12112_27_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram869_run0 0 0 2 3 (71565033075745) false).map Grid.toRows)
private def box12112_27_gram869_left : Option (Grid 12) := box12112_27_gram869_leftRows.map Grid.ofRows
private theorem box12112_27_gram869_left_eq : splitChild? row12112Orientation.signs box12112_27_gram869_run0 0 0 2 3 (71565033075745) false = box12112_27_gram869_left := by decide +kernel

private def box12112_27_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram869_run0 0 0 2 3 (71565033075745) true).map Grid.toRows)
private def box12112_27_gram869_right : Option (Grid 12) := box12112_27_gram869_rightRows.map Grid.ofRows
private theorem box12112_27_gram869_right_eq : splitChild? row12112Orientation.signs box12112_27_gram869_run0 0 0 2 3 (71565033075745) true = box12112_27_gram869_right := by decide +kernel

private def box12112_27_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram869_left.bind (run row12112Orientation.signs 26 0xb1a4b172a152b4325132a2b143214210b1a5a194b563b263425353825182b372b172b36291626532813271326132513240312130))).map Grid.toRows)
private def box12112_27_gram870_run0 : Option (Grid 12) := box12112_27_gram870_run0Rows.map Grid.ofRows
private theorem box12112_27_gram870_run0_eq : (box12112_27_gram869_left.bind (run row12112Orientation.signs 26 0xb1a4b172a152b4325132a2b143214210b1a5a194b563b263425353825182b372b172b36291626532813271326132513240312130)) = box12112_27_gram870_run0 := by decide +kernel

private theorem box12112_27_gram870_run : box12112_27_gram869_left.bind (run row12112Orientation.signs 26 0xb1a4b172a152b4325132a2b143214210b1a5a194b563b263425353825182b372b172b36291626532813271326132513240312130) = box12112_27_gram870_run0 :=
  box12112_27_gram870_run0_eq

def box12112_27_gram870 : Tree 12 := .close 26 0xb1a4b172a152b4325132a2b143214210b1a5a194b563b263425353825182b372b172b36291626532813271326132513240312130
private theorem box12112_27_gram870_checked : box12112_27_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram869_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram870_run (by decide +kernel)

private def box12112_27_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram869_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram871_run0 : Option (Grid 12) := box12112_27_gram871_run0Rows.map Grid.ofRows
private theorem box12112_27_gram871_run0_eq : (box12112_27_gram869_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram871_run0 := by decide +kernel

private theorem box12112_27_gram871_run : box12112_27_gram869_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram871_run0 :=
  box12112_27_gram871_run0_eq

def box12112_27_gram871 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram871_checked : box12112_27_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram869_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram871_run (by decide +kernel)

def box12112_27_gram869 : Tree 12 := .split 9 0xb263b372b263b372439172857283b2639362 2 3 (71565033075745) box12112_27_gram870 box12112_27_gram871
private theorem box12112_27_gram869_checked : box12112_27_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram868_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram869_run box12112_27_gram869_left_eq box12112_27_gram869_right_eq box12112_27_gram870_checked box12112_27_gram871_checked

private def box12112_27_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram868_right.bind (run row12112Orientation.signs 18 0xb263b372b3624210b263b372b3624031b263b372b3624391b263b372936292717285b263))).map Grid.toRows)
private def box12112_27_gram872_run0 : Option (Grid 12) := box12112_27_gram872_run0Rows.map Grid.ofRows
private theorem box12112_27_gram872_run0_eq : (box12112_27_gram868_right.bind (run row12112Orientation.signs 18 0xb263b372b3624210b263b372b3624031b263b372b3624391b263b372936292717285b263)) = box12112_27_gram872_run0 := by decide +kernel

private theorem box12112_27_gram872_run : box12112_27_gram868_right.bind (run row12112Orientation.signs 18 0xb263b372b3624210b263b372b3624031b263b372b3624391b263b372936292717285b263) = box12112_27_gram872_run0 :=
  box12112_27_gram872_run0_eq

private def box12112_27_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram872_run0 0 0 2 3 (71565033075745) false).map Grid.toRows)
private def box12112_27_gram872_left : Option (Grid 12) := box12112_27_gram872_leftRows.map Grid.ofRows
private theorem box12112_27_gram872_left_eq : splitChild? row12112Orientation.signs box12112_27_gram872_run0 0 0 2 3 (71565033075745) false = box12112_27_gram872_left := by decide +kernel

private def box12112_27_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram872_run0 0 0 2 3 (71565033075745) true).map Grid.toRows)
private def box12112_27_gram872_right : Option (Grid 12) := box12112_27_gram872_rightRows.map Grid.ofRows
private theorem box12112_27_gram872_right_eq : splitChild? row12112Orientation.signs box12112_27_gram872_run0 0 0 2 3 (71565033075745) true = box12112_27_gram872_right := by decide +kernel

private def box12112_27_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram872_left.bind (run row12112Orientation.signs 26 0xb1a4a194a9549582a152b432b132a2b192614351425154bab1a5a194b563b263b372b36291626532b432b1326132513243212130))).map Grid.toRows)
private def box12112_27_gram873_run0 : Option (Grid 12) := box12112_27_gram873_run0Rows.map Grid.ofRows
private theorem box12112_27_gram873_run0_eq : (box12112_27_gram872_left.bind (run row12112Orientation.signs 26 0xb1a4a194a9549582a152b432b132a2b192614351425154bab1a5a194b563b263b372b36291626532b432b1326132513243212130)) = box12112_27_gram873_run0 := by decide +kernel

private theorem box12112_27_gram873_run : box12112_27_gram872_left.bind (run row12112Orientation.signs 26 0xb1a4a194a9549582a152b432b132a2b192614351425154bab1a5a194b563b263b372b36291626532b432b1326132513243212130) = box12112_27_gram873_run0 :=
  box12112_27_gram873_run0_eq

def box12112_27_gram873 : Tree 12 := .close 26 0xb1a4a194a9549582a152b432b132a2b192614351425154bab1a5a194b563b263b372b36291626532b432b1326132513243212130
private theorem box12112_27_gram873_checked : box12112_27_gram873.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram872_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram873_run (by decide +kernel)

private def box12112_27_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram872_right.bind (run row12112Orientation.signs 13 0xb241b42142969271645154ba7283b5636532b432b13243212130))).map Grid.toRows)
private def box12112_27_gram874_run0 : Option (Grid 12) := box12112_27_gram874_run0Rows.map Grid.ofRows
private theorem box12112_27_gram874_run0_eq : (box12112_27_gram872_right.bind (run row12112Orientation.signs 13 0xb241b42142969271645154ba7283b5636532b432b13243212130)) = box12112_27_gram874_run0 := by decide +kernel

private theorem box12112_27_gram874_run : box12112_27_gram872_right.bind (run row12112Orientation.signs 13 0xb241b42142969271645154ba7283b5636532b432b13243212130) = box12112_27_gram874_run0 :=
  box12112_27_gram874_run0_eq

def box12112_27_gram874 : Tree 12 := .close 13 0xb241b42142969271645154ba7283b5636532b432b13243212130
private theorem box12112_27_gram874_checked : box12112_27_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram872_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram874_run (by decide +kernel)

def box12112_27_gram872 : Tree 12 := .split 18 0xb263b372b3624210b263b372b3624031b263b372b3624391b263b372936292717285b263 2 3 (71565033075745) box12112_27_gram873 box12112_27_gram874
private theorem box12112_27_gram872_checked : box12112_27_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram868_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram872_run box12112_27_gram872_left_eq box12112_27_gram872_right_eq box12112_27_gram873_checked box12112_27_gram874_checked

def box12112_27_gram868 : Tree 12 := .split 2 0x91626132 2 8 (-129890654105475) box12112_27_gram869 box12112_27_gram872
private theorem box12112_27_gram868_checked : box12112_27_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram860_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram868_run box12112_27_gram868_left_eq box12112_27_gram868_right_eq box12112_27_gram869_checked box12112_27_gram872_checked

def box12112_27_gram860 : Tree 12 := .split 11 0x92717521b160728572837563b0634253513260322130 3 6 (79414942789378) box12112_27_gram861 box12112_27_gram868
private theorem box12112_27_gram860_checked : box12112_27_gram860.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram852_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram860_run box12112_27_gram860_left_eq box12112_27_gram860_right_eq box12112_27_gram861_checked box12112_27_gram868_checked

def box12112_27_gram852 : Tree 12 := .split 0 0x0 2 3 (65374326170382) box12112_27_gram853 box12112_27_gram860
private theorem box12112_27_gram852_checked : box12112_27_gram852.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram840_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram852_run box12112_27_gram852_left_eq box12112_27_gram852_right_eq box12112_27_gram853_checked box12112_27_gram860_checked

def box12112_27_gram840 : Tree 12 := .split 4 0x7683516265326132 2 8 (-141186272924060) box12112_27_gram841 box12112_27_gram852
private theorem box12112_27_gram840_checked : box12112_27_gram840.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram839_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram840_run box12112_27_gram840_left_eq box12112_27_gram840_right_eq box12112_27_gram841_checked box12112_27_gram852_checked

private def box12112_27_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram839_right.bind (run row12112Orientation.signs 7 0xb173756372637683516265326132))).map Grid.toRows)
private def box12112_27_gram875_run0 : Option (Grid 12) := box12112_27_gram875_run0Rows.map Grid.ofRows
private theorem box12112_27_gram875_run0_eq : (box12112_27_gram839_right.bind (run row12112Orientation.signs 7 0xb173756372637683516265326132)) = box12112_27_gram875_run0 := by decide +kernel

private theorem box12112_27_gram875_run : box12112_27_gram839_right.bind (run row12112Orientation.signs 7 0xb173756372637683516265326132) = box12112_27_gram875_run0 :=
  box12112_27_gram875_run0_eq

private def box12112_27_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram875_run0 0 0 2 8 (-141186272924060) false).map Grid.toRows)
private def box12112_27_gram875_left : Option (Grid 12) := box12112_27_gram875_leftRows.map Grid.ofRows
private theorem box12112_27_gram875_left_eq : splitChild? row12112Orientation.signs box12112_27_gram875_run0 0 0 2 8 (-141186272924060) false = box12112_27_gram875_left := by decide +kernel

private def box12112_27_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram875_run0 0 0 2 8 (-141186272924060) true).map Grid.toRows)
private def box12112_27_gram875_right : Option (Grid 12) := box12112_27_gram875_rightRows.map Grid.ofRows
private theorem box12112_27_gram875_right_eq : splitChild? row12112Orientation.signs box12112_27_gram875_run0 0 0 2 8 (-141186272924060) true = box12112_27_gram875_right := by decide +kernel

private def box12112_27_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram875_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_27_gram876_run0 : Option (Grid 12) := box12112_27_gram876_run0Rows.map Grid.ofRows
private theorem box12112_27_gram876_run0_eq : (box12112_27_gram875_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_27_gram876_run0 := by decide +kernel

private theorem box12112_27_gram876_run : box12112_27_gram875_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_27_gram876_run0 :=
  box12112_27_gram876_run0_eq

private def box12112_27_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram876_run0 0 0 2 3 (65374326170382) false).map Grid.toRows)
private def box12112_27_gram876_left : Option (Grid 12) := box12112_27_gram876_leftRows.map Grid.ofRows
private theorem box12112_27_gram876_left_eq : splitChild? row12112Orientation.signs box12112_27_gram876_run0 0 0 2 3 (65374326170382) false = box12112_27_gram876_left := by decide +kernel

private def box12112_27_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram876_run0 0 0 2 3 (65374326170382) true).map Grid.toRows)
private def box12112_27_gram876_right : Option (Grid 12) := box12112_27_gram876_rightRows.map Grid.ofRows
private theorem box12112_27_gram876_right_eq : splitChild? row12112Orientation.signs box12112_27_gram876_run0 0 0 2 3 (65374326170382) true = box12112_27_gram876_right := by decide +kernel

private def box12112_27_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram876_left.bind (run row12112Orientation.signs 32 0xa3b7b873b263b372b362b032a721a3b8a194b873b263b3729172b362b263b372b263b372b36290627285b263b063b3728052503292717521728572837183b2635063815265328132513260322130))).map Grid.toRows)
private def box12112_27_gram877_run0 : Option (Grid 12) := box12112_27_gram877_run0Rows.map Grid.ofRows
private theorem box12112_27_gram877_run0_eq : (box12112_27_gram876_left.bind (run row12112Orientation.signs 32 0xa3b7b873b263b372b362b032a721a3b8a194b873b263b3729172b362b263b372b263b372b36290627285b263b063b3728052503292717521728572837183b2635063815265328132513260322130)) = box12112_27_gram877_run0 := by decide +kernel

private def box12112_27_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram877_run0.bind (run row12112Orientation.signs 7 0xa3b7b873b263b372b362b032a721))).map Grid.toRows)
private def box12112_27_gram877_run32 : Option (Grid 12) := box12112_27_gram877_run32Rows.map Grid.ofRows
private theorem box12112_27_gram877_run32_eq : (box12112_27_gram877_run0.bind (run row12112Orientation.signs 7 0xa3b7b873b263b372b362b032a721)) = box12112_27_gram877_run32 := by decide +kernel

private theorem box12112_27_gram877_run : box12112_27_gram876_left.bind (run row12112Orientation.signs 39 0xa3b7b873b263b372b362b032a721a3b8a194b873b263b3729172b362b263b372b263b372b36290627285b263b063b3728052503292717521728572837183b2635063815265328132513260322130) = box12112_27_gram877_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xa3b7b873b263b372b362b032a721a3b8a194b873b263b3729172b362b263b372b263b372b36290627285b263b063b3728052503292717521728572837183b2635063815265328132513260322130 box12112_27_gram877_run0_eq (box12112_27_gram877_run32_eq)

private def box12112_27_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram877_run32 0 0 3 6 (102968586979595) false).map Grid.toRows)
private def box12112_27_gram877_left : Option (Grid 12) := box12112_27_gram877_leftRows.map Grid.ofRows
private theorem box12112_27_gram877_left_eq : splitChild? row12112Orientation.signs box12112_27_gram877_run32 0 0 3 6 (102968586979595) false = box12112_27_gram877_left := by decide +kernel

private def box12112_27_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram877_run32 0 0 3 6 (102968586979595) true).map Grid.toRows)
private def box12112_27_gram877_right : Option (Grid 12) := box12112_27_gram877_rightRows.map Grid.ofRows
private theorem box12112_27_gram877_right_eq : splitChild? row12112Orientation.signs box12112_27_gram877_run32 0 0 3 6 (102968586979595) true = box12112_27_gram877_right := by decide +kernel

private def box12112_27_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram877_left.bind (run row12112Orientation.signs 26 0xb1a4a152b432b13243214210a2b8a8b542a5b583b873b372b3624391a2b8a8b5b873b563b263b372b36293629162653261329271))).map Grid.toRows)
private def box12112_27_gram878_run0 : Option (Grid 12) := box12112_27_gram878_run0Rows.map Grid.ofRows
private theorem box12112_27_gram878_run0_eq : (box12112_27_gram877_left.bind (run row12112Orientation.signs 26 0xb1a4a152b432b13243214210a2b8a8b542a5b583b873b372b3624391a2b8a8b5b873b563b263b372b36293629162653261329271)) = box12112_27_gram878_run0 := by decide +kernel

private theorem box12112_27_gram878_run : box12112_27_gram877_left.bind (run row12112Orientation.signs 26 0xb1a4a152b432b13243214210a2b8a8b542a5b583b873b372b3624391a2b8a8b5b873b563b263b372b36293629162653261329271) = box12112_27_gram878_run0 :=
  box12112_27_gram878_run0_eq

def box12112_27_gram878 : Tree 12 := .close 26 0xb1a4a152b432b13243214210a2b8a8b542a5b583b873b372b3624391a2b8a8b5b873b563b263b372b36293629162653261329271
private theorem box12112_27_gram878_checked : box12112_27_gram878.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram877_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram878_run (by decide +kernel)

private def box12112_27_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram877_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b43271324391425151baa2b8a1b893b654969586a8b57285a19482b372b3b583b183b8738673b563b263b372b362916276326532b132a1326132b980))).map Grid.toRows)
private def box12112_27_gram879_run0 : Option (Grid 12) := box12112_27_gram879_run0Rows.map Grid.ofRows
private theorem box12112_27_gram879_run0_eq : (box12112_27_gram877_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1729172a152b43271324391425151baa2b8a1b893b654969586a8b57285a19482b372b3b583b183b8738673b563b263b372b362916276326532b132a1326132b980)) = box12112_27_gram879_run0 := by decide +kernel

private def box12112_27_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram879_run0.bind (run row12112Orientation.signs 3 0xb1a4a194b172))).map Grid.toRows)
private def box12112_27_gram879_run32 : Option (Grid 12) := box12112_27_gram879_run32Rows.map Grid.ofRows
private theorem box12112_27_gram879_run32_eq : (box12112_27_gram879_run0.bind (run row12112Orientation.signs 3 0xb1a4a194b172)) = box12112_27_gram879_run32 := by decide +kernel

private theorem box12112_27_gram879_run : box12112_27_gram877_right.bind (run row12112Orientation.signs 35 0xb1a4a194b1729172a152b43271324391425151baa2b8a1b893b654969586a8b57285a19482b372b3b583b183b8738673b563b263b372b362916276326532b132a1326132b980) = box12112_27_gram879_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb1a4a194b1729172a152b43271324391425151baa2b8a1b893b654969586a8b57285a19482b372b3b583b183b8738673b563b263b372b362916276326532b132a1326132b980 box12112_27_gram879_run0_eq (box12112_27_gram879_run32_eq)

def box12112_27_gram879 : Tree 12 := .close 35 0xb1a4a194b1729172a152b43271324391425151baa2b8a1b893b654969586a8b57285a19482b372b3b583b183b8738673b563b263b372b362916276326532b132a1326132b980
private theorem box12112_27_gram879_checked : box12112_27_gram879.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram877_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram879_run (by decide +kernel)

def box12112_27_gram877 : Tree 12 := .split 39 0xa3b7b873b263b372b362b032a721a3b8a194b873b263b3729172b362b263b372b263b372b36290627285b263b063b3728052503292717521728572837183b2635063815265328132513260322130 3 6 (102968586979595) box12112_27_gram878 box12112_27_gram879
private theorem box12112_27_gram877_checked : box12112_27_gram877.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram876_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram877_run box12112_27_gram877_left_eq box12112_27_gram877_right_eq box12112_27_gram878_checked box12112_27_gram879_checked

private def box12112_27_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram876_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram880_run0 : Option (Grid 12) := box12112_27_gram880_run0Rows.map Grid.ofRows
private theorem box12112_27_gram880_run0_eq : (box12112_27_gram876_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram880_run0 := by decide +kernel

private theorem box12112_27_gram880_run : box12112_27_gram876_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram880_run0 :=
  box12112_27_gram880_run0_eq

def box12112_27_gram880 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram880_checked : box12112_27_gram880.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram876_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram880_run (by decide +kernel)

def box12112_27_gram876 : Tree 12 := .split 1 0xa285 2 3 (65374326170382) box12112_27_gram877 box12112_27_gram880
private theorem box12112_27_gram876_checked : box12112_27_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram875_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram876_run box12112_27_gram876_left_eq box12112_27_gram876_right_eq box12112_27_gram877_checked box12112_27_gram880_checked

private def box12112_27_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram875_right.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263))).map Grid.toRows)
private def box12112_27_gram881_run0 : Option (Grid 12) := box12112_27_gram881_run0Rows.map Grid.ofRows
private theorem box12112_27_gram881_run0_eq : (box12112_27_gram875_right.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263)) = box12112_27_gram881_run0 := by decide +kernel

private theorem box12112_27_gram881_run : box12112_27_gram875_right.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263) = box12112_27_gram881_run0 :=
  box12112_27_gram881_run0_eq

private def box12112_27_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram881_run0 0 0 2 3 (65374326170382) false).map Grid.toRows)
private def box12112_27_gram881_left : Option (Grid 12) := box12112_27_gram881_leftRows.map Grid.ofRows
private theorem box12112_27_gram881_left_eq : splitChild? row12112Orientation.signs box12112_27_gram881_run0 0 0 2 3 (65374326170382) false = box12112_27_gram881_left := by decide +kernel

private def box12112_27_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram881_run0 0 0 2 3 (65374326170382) true).map Grid.toRows)
private def box12112_27_gram881_right : Option (Grid 12) := box12112_27_gram881_rightRows.map Grid.ofRows
private theorem box12112_27_gram881_right_eq : splitChild? row12112Orientation.signs box12112_27_gram881_run0 0 0 2 3 (65374326170382) true = box12112_27_gram881_right := by decide +kernel

private def box12112_27_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram881_left.bind (run row12112Orientation.signs 32 0xb941b421b98042a5b1a491a4a19480b3b873b3729172b3629062a152b432b1327132b03243919271425151baa2b893b65496a8b57285a19482b372b3b5839583b183b8738173b263b3729372b17291728172b362a152b532653271325132b98053b8a2b893b6a8b5728572b3b873b563b263b063b372b362906292717521b980728572b3b8737563b263b063b372b3629162b0629062653271325132603292712130))).map Grid.toRows)
private def box12112_27_gram882_run0 : Option (Grid 12) := box12112_27_gram882_run0Rows.map Grid.ofRows
private theorem box12112_27_gram882_run0_eq : (box12112_27_gram881_left.bind (run row12112Orientation.signs 32 0xb941b421b98042a5b1a491a4a19480b3b873b3729172b3629062a152b432b1327132b03243919271425151baa2b893b65496a8b57285a19482b372b3b5839583b183b8738173b263b3729372b17291728172b362a152b532653271325132b98053b8a2b893b6a8b5728572b3b873b563b263b063b372b362906292717521b980728572b3b8737563b263b063b372b3629162b0629062653271325132603292712130)) = box12112_27_gram882_run0 := by decide +kernel

private def box12112_27_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram882_run0.bind (run row12112Orientation.signs 32 0xb941b421b98042a5b1a491a4a19480b3b873b3729172b3629062a152b432b1327132b03243919271425151baa2b893b65496a8b57285a19482b372b3b5839583b183b8738173b263b3729372b17291728172b362a152b532653271325132b98053b8))).map Grid.toRows)
private def box12112_27_gram882_run32 : Option (Grid 12) := box12112_27_gram882_run32Rows.map Grid.ofRows
private theorem box12112_27_gram882_run32_eq : (box12112_27_gram882_run0.bind (run row12112Orientation.signs 32 0xb941b421b98042a5b1a491a4a19480b3b873b3729172b3629062a152b432b1327132b03243919271425151baa2b893b65496a8b57285a19482b372b3b5839583b183b8738173b263b3729372b17291728172b362a152b532653271325132b98053b8)) = box12112_27_gram882_run32 := by decide +kernel

private def box12112_27_gram882_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram882_run32.bind (run row12112Orientation.signs 17 0xb941b421b98042a5b1a491a4a19480b3b873b3729172b3629062a152b432b1327132))).map Grid.toRows)
private def box12112_27_gram882_run64 : Option (Grid 12) := box12112_27_gram882_run64Rows.map Grid.ofRows
private theorem box12112_27_gram882_run64_eq : (box12112_27_gram882_run32.bind (run row12112Orientation.signs 17 0xb941b421b98042a5b1a491a4a19480b3b873b3729172b3629062a152b432b1327132)) = box12112_27_gram882_run64 := by decide +kernel

private theorem box12112_27_gram882_run : box12112_27_gram881_left.bind (run row12112Orientation.signs 81 0xb941b421b98042a5b1a491a4a19480b3b873b3729172b3629062a152b432b1327132b03243919271425151baa2b893b65496a8b57285a19482b372b3b5839583b183b8738173b263b3729372b17291728172b362a152b532653271325132b98053b8a2b893b6a8b5728572b3b873b563b263b063b372b362906292717521b980728572b3b8737563b263b063b372b3629162b0629062653271325132603292712130) = box12112_27_gram882_run64 :=
  run_from_eq row12112Orientation.signs 32 49 0xb941b421b98042a5b1a491a4a19480b3b873b3729172b3629062a152b432b1327132b03243919271425151baa2b893b65496a8b57285a19482b372b3b5839583b183b8738173b263b3729372b17291728172b362a152b532653271325132b98053b8a2b893b6a8b5728572b3b873b563b263b063b372b362906292717521b980728572b3b8737563b263b063b372b3629162b0629062653271325132603292712130 box12112_27_gram882_run0_eq (run_from_eq row12112Orientation.signs 32 17 0xb941b421b98042a5b1a491a4a19480b3b873b3729172b3629062a152b432b1327132b03243919271425151baa2b893b65496a8b57285a19482b372b3b5839583b183b8738173b263b3729372b17291728172b362a152b532653271325132b98053b8 box12112_27_gram882_run32_eq (box12112_27_gram882_run64_eq))

def box12112_27_gram882 : Tree 12 := .close 81 0xb941b421b98042a5b1a491a4a19480b3b873b3729172b3629062a152b432b1327132b03243919271425151baa2b893b65496a8b57285a19482b372b3b5839583b183b8738173b263b3729372b17291728172b362a152b532653271325132b98053b8a2b893b6a8b5728572b3b873b563b263b063b372b362906292717521b980728572b3b8737563b263b063b372b3629162b0629062653271325132603292712130
private theorem box12112_27_gram882_checked : box12112_27_gram882.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram881_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram882_run (by decide +kernel)

private def box12112_27_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram881_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372728575214210728571837563b2637263815265328132513292712130))).map Grid.toRows)
private def box12112_27_gram883_run0 : Option (Grid 12) := box12112_27_gram883_run0Rows.map Grid.ofRows
private theorem box12112_27_gram883_run0_eq : (box12112_27_gram881_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372728575214210728571837563b2637263815265328132513292712130)) = box12112_27_gram883_run0 := by decide +kernel

private theorem box12112_27_gram883_run : box12112_27_gram881_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372728575214210728571837563b2637263815265328132513292712130) = box12112_27_gram883_run0 :=
  box12112_27_gram883_run0_eq

private def box12112_27_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram883_run0 0 0 3 6 (102968586979595) false).map Grid.toRows)
private def box12112_27_gram883_left : Option (Grid 12) := box12112_27_gram883_leftRows.map Grid.ofRows
private theorem box12112_27_gram883_left_eq : splitChild? row12112Orientation.signs box12112_27_gram883_run0 0 0 3 6 (102968586979595) false = box12112_27_gram883_left := by decide +kernel

private def box12112_27_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram883_run0 0 0 3 6 (102968586979595) true).map Grid.toRows)
private def box12112_27_gram883_right : Option (Grid 12) := box12112_27_gram883_rightRows.map Grid.ofRows
private theorem box12112_27_gram883_right_eq : splitChild? row12112Orientation.signs box12112_27_gram883_run0 0 0 3 6 (102968586979595) true = box12112_27_gram883_right := by decide +kernel

private def box12112_27_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram883_left.bind (run row12112Orientation.signs 32 0xb142b13242b1b4514251b521b32154ba51bab1a4b563b372a152b432b13243214210a2b8a8b542a5b873b563b263b372b3624031a2b8a8b5b873b563b263b372b3624391b2637263b372b36293629271a1947683b2637263b372b362916265326132))).map Grid.toRows)
private def box12112_27_gram884_run0 : Option (Grid 12) := box12112_27_gram884_run0Rows.map Grid.ofRows
private theorem box12112_27_gram884_run0_eq : (box12112_27_gram883_left.bind (run row12112Orientation.signs 32 0xb142b13242b1b4514251b521b32154ba51bab1a4b563b372a152b432b13243214210a2b8a8b542a5b873b563b263b372b3624031a2b8a8b5b873b563b263b372b3624391b2637263b372b36293629271a1947683b2637263b372b362916265326132)) = box12112_27_gram884_run0 := by decide +kernel

private def box12112_27_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram884_run0.bind (run row12112Orientation.signs 17 0xb142b13242b1b4514251b521b32154ba51bab1a4b563b372a152b432b13243214210))).map Grid.toRows)
private def box12112_27_gram884_run32 : Option (Grid 12) := box12112_27_gram884_run32Rows.map Grid.ofRows
private theorem box12112_27_gram884_run32_eq : (box12112_27_gram884_run0.bind (run row12112Orientation.signs 17 0xb142b13242b1b4514251b521b32154ba51bab1a4b563b372a152b432b13243214210)) = box12112_27_gram884_run32 := by decide +kernel

private theorem box12112_27_gram884_run : box12112_27_gram883_left.bind (run row12112Orientation.signs 49 0xb142b13242b1b4514251b521b32154ba51bab1a4b563b372a152b432b13243214210a2b8a8b542a5b873b563b263b372b3624031a2b8a8b5b873b563b263b372b3624391b2637263b372b36293629271a1947683b2637263b372b362916265326132) = box12112_27_gram884_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb142b13242b1b4514251b521b32154ba51bab1a4b563b372a152b432b13243214210a2b8a8b542a5b873b563b263b372b3624031a2b8a8b5b873b563b263b372b3624391b2637263b372b36293629271a1947683b2637263b372b362916265326132 box12112_27_gram884_run0_eq (box12112_27_gram884_run32_eq)

def box12112_27_gram884 : Tree 12 := .close 49 0xb142b13242b1b4514251b521b32154ba51bab1a4b563b372a152b432b13243214210a2b8a8b542a5b873b563b263b372b3624031a2b8a8b5b873b563b263b372b3624391b2637263b372b36293629271a1947683b2637263b372b362916265326132
private theorem box12112_27_gram884_checked : box12112_27_gram884.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram883_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram884_run (by decide +kernel)

private def box12112_27_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram883_right.bind (run row12112Orientation.signs 25 0xb1a4a152b432b1324321a2b8a8b542a5b583b873b3724391a2b893b6a8b5a194b873b563b2637263b372b362916265326132))).map Grid.toRows)
private def box12112_27_gram885_run0 : Option (Grid 12) := box12112_27_gram885_run0Rows.map Grid.ofRows
private theorem box12112_27_gram885_run0_eq : (box12112_27_gram883_right.bind (run row12112Orientation.signs 25 0xb1a4a152b432b1324321a2b8a8b542a5b583b873b3724391a2b893b6a8b5a194b873b563b2637263b372b362916265326132)) = box12112_27_gram885_run0 := by decide +kernel

private theorem box12112_27_gram885_run : box12112_27_gram883_right.bind (run row12112Orientation.signs 25 0xb1a4a152b432b1324321a2b8a8b542a5b583b873b3724391a2b893b6a8b5a194b873b563b2637263b372b362916265326132) = box12112_27_gram885_run0 :=
  box12112_27_gram885_run0_eq

def box12112_27_gram885 : Tree 12 := .close 25 0xb1a4a152b432b1324321a2b8a8b542a5b583b873b3724391a2b893b6a8b5a194b873b563b2637263b372b362916265326132
private theorem box12112_27_gram885_checked : box12112_27_gram885.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram883_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram885_run (by decide +kernel)

def box12112_27_gram883 : Tree 12 := .split 18 0xb263b372b263b372728575214210728571837563b2637263815265328132513292712130 3 6 (102968586979595) box12112_27_gram884 box12112_27_gram885
private theorem box12112_27_gram883_checked : box12112_27_gram883.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram881_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram883_run box12112_27_gram883_left_eq box12112_27_gram883_right_eq box12112_27_gram884_checked box12112_27_gram885_checked

def box12112_27_gram881 : Tree 12 := .split 23 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b263 2 3 (65374326170382) box12112_27_gram882 box12112_27_gram883
private theorem box12112_27_gram881_checked : box12112_27_gram881.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram875_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram881_run box12112_27_gram881_left_eq box12112_27_gram881_right_eq box12112_27_gram882_checked box12112_27_gram883_checked

def box12112_27_gram875 : Tree 12 := .split 7 0xb173756372637683516265326132 2 8 (-141186272924060) box12112_27_gram876 box12112_27_gram881
private theorem box12112_27_gram875_checked : box12112_27_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram839_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram875_run box12112_27_gram875_left_eq box12112_27_gram875_right_eq box12112_27_gram876_checked box12112_27_gram881_checked

def box12112_27_gram839 : Tree 12 := .split 1 0x2130 3 6 (91191764884487) box12112_27_gram840 box12112_27_gram875
theorem box12112_27_gram839_checked : box12112_27_gram839.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram827_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram839_run box12112_27_gram839_left_eq box12112_27_gram839_right_eq box12112_27_gram840_checked box12112_27_gram875_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
