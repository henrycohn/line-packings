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
private def box12112_27_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram736_right.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_27_gram770_run0 : Option (Grid 12) := box12112_27_gram770_run0Rows.map Grid.ofRows
private theorem box12112_27_gram770_run0_eq : (box12112_27_gram736_right.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_27_gram770_run0 := by decide +kernel

private theorem box12112_27_gram770_run : box12112_27_gram736_right.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_27_gram770_run0 :=
  box12112_27_gram770_run0_eq

private def box12112_27_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram770_run0 0 0 2 8 (-141186272924060) false).map Grid.toRows)
private def box12112_27_gram770_left : Option (Grid 12) := box12112_27_gram770_leftRows.map Grid.ofRows
private theorem box12112_27_gram770_left_eq : splitChild? row12112Orientation.signs box12112_27_gram770_run0 0 0 2 8 (-141186272924060) false = box12112_27_gram770_left := by decide +kernel

private def box12112_27_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram770_run0 0 0 2 8 (-141186272924060) true).map Grid.toRows)
private def box12112_27_gram770_right : Option (Grid 12) := box12112_27_gram770_rightRows.map Grid.ofRows
private theorem box12112_27_gram770_right_eq : splitChild? row12112Orientation.signs box12112_27_gram770_run0 0 0 2 8 (-141186272924060) true = box12112_27_gram770_right := by decide +kernel

private def box12112_27_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram770_left.bind (run row12112Orientation.signs 1 0xb162))).map Grid.toRows)
private def box12112_27_gram771_run0 : Option (Grid 12) := box12112_27_gram771_run0Rows.map Grid.ofRows
private theorem box12112_27_gram771_run0_eq : (box12112_27_gram770_left.bind (run row12112Orientation.signs 1 0xb162)) = box12112_27_gram771_run0 := by decide +kernel

private theorem box12112_27_gram771_run : box12112_27_gram770_left.bind (run row12112Orientation.signs 1 0xb162) = box12112_27_gram771_run0 :=
  box12112_27_gram771_run0_eq

private def box12112_27_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram771_run0 0 0 2 3 (65374326170382) false).map Grid.toRows)
private def box12112_27_gram771_left : Option (Grid 12) := box12112_27_gram771_leftRows.map Grid.ofRows
private theorem box12112_27_gram771_left_eq : splitChild? row12112Orientation.signs box12112_27_gram771_run0 0 0 2 3 (65374326170382) false = box12112_27_gram771_left := by decide +kernel

private def box12112_27_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram771_run0 0 0 2 3 (65374326170382) true).map Grid.toRows)
private def box12112_27_gram771_right : Option (Grid 12) := box12112_27_gram771_rightRows.map Grid.ofRows
private theorem box12112_27_gram771_right_eq : splitChild? row12112Orientation.signs box12112_27_gram771_run0 0 0 2 3 (65374326170382) true = box12112_27_gram771_right := by decide +kernel

private def box12112_27_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram771_left.bind (run row12112Orientation.signs 11 0x72857521728592717521728371838152813251322130))).map Grid.toRows)
private def box12112_27_gram772_run0 : Option (Grid 12) := box12112_27_gram772_run0Rows.map Grid.ofRows
private theorem box12112_27_gram772_run0_eq : (box12112_27_gram771_left.bind (run row12112Orientation.signs 11 0x72857521728592717521728371838152813251322130)) = box12112_27_gram772_run0 := by decide +kernel

private theorem box12112_27_gram772_run : box12112_27_gram771_left.bind (run row12112Orientation.signs 11 0x72857521728592717521728371838152813251322130) = box12112_27_gram772_run0 :=
  box12112_27_gram772_run0_eq

private def box12112_27_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram772_run0 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram772_left : Option (Grid 12) := box12112_27_gram772_leftRows.map Grid.ofRows
private theorem box12112_27_gram772_left_eq : splitChild? row12112Orientation.signs box12112_27_gram772_run0 0 0 3 6 (55861298599161) false = box12112_27_gram772_left := by decide +kernel

private def box12112_27_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram772_run0 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram772_right : Option (Grid 12) := box12112_27_gram772_rightRows.map Grid.ofRows
private theorem box12112_27_gram772_right_eq : splitChild? row12112Orientation.signs box12112_27_gram772_run0 0 0 3 6 (55861298599161) true = box12112_27_gram772_right := by decide +kernel

private def box12112_27_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram772_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b372936243919271a1949183b26393626532))).map Grid.toRows)
private def box12112_27_gram773_run0 : Option (Grid 12) := box12112_27_gram773_run0Rows.map Grid.ofRows
private theorem box12112_27_gram773_run0_eq : (box12112_27_gram772_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b372936243919271a1949183b26393626532)) = box12112_27_gram773_run0 := by decide +kernel

private theorem box12112_27_gram773_run : box12112_27_gram772_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b372936243919271a1949183b26393626532) = box12112_27_gram773_run0 :=
  box12112_27_gram773_run0_eq

private def box12112_27_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram773_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram773_left : Option (Grid 12) := box12112_27_gram773_leftRows.map Grid.ofRows
private theorem box12112_27_gram773_left_eq : splitChild? row12112Orientation.signs box12112_27_gram773_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram773_left := by decide +kernel

private def box12112_27_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram773_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram773_right : Option (Grid 12) := box12112_27_gram773_rightRows.map Grid.ofRows
private theorem box12112_27_gram773_right_eq : splitChild? row12112Orientation.signs box12112_27_gram773_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram773_right := by decide +kernel

private def box12112_27_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram773_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram774_run0 : Option (Grid 12) := box12112_27_gram774_run0Rows.map Grid.ofRows
private theorem box12112_27_gram774_run0_eq : (box12112_27_gram773_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram774_run0 := by decide +kernel

private theorem box12112_27_gram774_run : box12112_27_gram773_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram774_run0 :=
  box12112_27_gram774_run0_eq

def box12112_27_gram774 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram774_checked : box12112_27_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram773_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram774_run (by decide +kernel)

private def box12112_27_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram773_right.bind (run row12112Orientation.signs 32 0xa143a3b243b2a1b2b372a352a152b432a2b142b14351a2514251a321532154ba51baa3b7b1a4b563b263b372a152b432b132a2b14391a2514251a34154bab1a59183b563b263b372b1729362b432b132713251324391927172859183b26342535382b3728132))).map Grid.toRows)
private def box12112_27_gram775_run0 : Option (Grid 12) := box12112_27_gram775_run0Rows.map Grid.ofRows
private theorem box12112_27_gram775_run0_eq : (box12112_27_gram773_right.bind (run row12112Orientation.signs 32 0xa143a3b243b2a1b2b372a352a152b432a2b142b14351a2514251a321532154ba51baa3b7b1a4b563b263b372a152b432b132a2b14391a2514251a34154bab1a59183b563b263b372b1729362b432b132713251324391927172859183b26342535382b3728132)) = box12112_27_gram775_run0 := by decide +kernel

private def box12112_27_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram775_run0.bind (run row12112Orientation.signs 19 0xa143a3b243b2a1b2b372a352a152b432a2b142b14351a2514251a321532154ba51baa3b7b1a4))).map Grid.toRows)
private def box12112_27_gram775_run32 : Option (Grid 12) := box12112_27_gram775_run32Rows.map Grid.ofRows
private theorem box12112_27_gram775_run32_eq : (box12112_27_gram775_run0.bind (run row12112Orientation.signs 19 0xa143a3b243b2a1b2b372a352a152b432a2b142b14351a2514251a321532154ba51baa3b7b1a4)) = box12112_27_gram775_run32 := by decide +kernel

private theorem box12112_27_gram775_run : box12112_27_gram773_right.bind (run row12112Orientation.signs 51 0xa143a3b243b2a1b2b372a352a152b432a2b142b14351a2514251a321532154ba51baa3b7b1a4b563b263b372a152b432b132a2b14391a2514251a34154bab1a59183b563b263b372b1729362b432b132713251324391927172859183b26342535382b3728132) = box12112_27_gram775_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xa143a3b243b2a1b2b372a352a152b432a2b142b14351a2514251a321532154ba51baa3b7b1a4b563b263b372a152b432b132a2b14391a2514251a34154bab1a59183b563b263b372b1729362b432b132713251324391927172859183b26342535382b3728132 box12112_27_gram775_run0_eq (box12112_27_gram775_run32_eq)

def box12112_27_gram775 : Tree 12 := .close 51 0xa143a3b243b2a1b2b372a352a152b432a2b142b14351a2514251a321532154ba51baa3b7b1a4b563b263b372a152b432b132a2b14391a2514251a34154bab1a59183b563b263b372b1729362b432b132713251324391927172859183b26342535382b3728132
private theorem box12112_27_gram775_checked : box12112_27_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram773_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram775_run (by decide +kernel)

def box12112_27_gram773 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b372936243919271a1949183b26393626532 2 8 (-152481891742646) box12112_27_gram774 box12112_27_gram775
private theorem box12112_27_gram773_checked : box12112_27_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram772_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram773_run box12112_27_gram773_left_eq box12112_27_gram773_right_eq box12112_27_gram774_checked box12112_27_gram775_checked

private theorem box12112_27_gram776_run : box12112_27_gram772_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram772_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram772_right

private def box12112_27_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram772_right 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram776_left : Option (Grid 12) := box12112_27_gram776_leftRows.map Grid.ofRows
private theorem box12112_27_gram776_left_eq : splitChild? row12112Orientation.signs box12112_27_gram772_right 0 0 2 8 (-152481891742646) false = box12112_27_gram776_left := by decide +kernel

private def box12112_27_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram772_right 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram776_right : Option (Grid 12) := box12112_27_gram776_rightRows.map Grid.ofRows
private theorem box12112_27_gram776_right_eq : splitChild? row12112Orientation.signs box12112_27_gram772_right 0 0 2 8 (-152481891742646) true = box12112_27_gram776_right := by decide +kernel

private def box12112_27_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram776_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram777_run0 : Option (Grid 12) := box12112_27_gram777_run0Rows.map Grid.ofRows
private theorem box12112_27_gram777_run0_eq : (box12112_27_gram776_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram777_run0 := by decide +kernel

private theorem box12112_27_gram777_run : box12112_27_gram776_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram777_run0 :=
  box12112_27_gram777_run0_eq

def box12112_27_gram777 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram777_checked : box12112_27_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram776_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram777_run (by decide +kernel)

private def box12112_27_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram776_right.bind (run row12112Orientation.signs 6 0xb263b372b263b3727285b263))).map Grid.toRows)
private def box12112_27_gram778_run0 : Option (Grid 12) := box12112_27_gram778_run0Rows.map Grid.ofRows
private theorem box12112_27_gram778_run0_eq : (box12112_27_gram776_right.bind (run row12112Orientation.signs 6 0xb263b372b263b3727285b263)) = box12112_27_gram778_run0 := by decide +kernel

private theorem box12112_27_gram778_run : box12112_27_gram776_right.bind (run row12112Orientation.signs 6 0xb263b372b263b3727285b263) = box12112_27_gram778_run0 :=
  box12112_27_gram778_run0_eq

private def box12112_27_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram778_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram778_left : Option (Grid 12) := box12112_27_gram778_leftRows.map Grid.ofRows
private theorem box12112_27_gram778_left_eq : splitChild? row12112Orientation.signs box12112_27_gram778_run0 0 0 2 3 (59183619265019) false = box12112_27_gram778_left := by decide +kernel

private def box12112_27_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram778_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram778_right : Option (Grid 12) := box12112_27_gram778_rightRows.map Grid.ofRows
private theorem box12112_27_gram778_right_eq : splitChild? row12112Orientation.signs box12112_27_gram778_run0 0 0 2 3 (59183619265019) true = box12112_27_gram778_right := by decide +kernel

private def box12112_27_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram778_left.bind (run row12112Orientation.signs 14 0x51bab1a5a1949183b5635382b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram779_run0 : Option (Grid 12) := box12112_27_gram779_run0Rows.map Grid.ofRows
private theorem box12112_27_gram779_run0_eq : (box12112_27_gram778_left.bind (run row12112Orientation.signs 14 0x51bab1a5a1949183b5635382b37293626532b1328132513292712130)) = box12112_27_gram779_run0 := by decide +kernel

private theorem box12112_27_gram779_run : box12112_27_gram778_left.bind (run row12112Orientation.signs 14 0x51bab1a5a1949183b5635382b37293626532b1328132513292712130) = box12112_27_gram779_run0 :=
  box12112_27_gram779_run0_eq

def box12112_27_gram779 : Tree 12 := .close 14 0x51bab1a5a1949183b5635382b37293626532b1328132513292712130
private theorem box12112_27_gram779_checked : box12112_27_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram778_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram779_run (by decide +kernel)

private def box12112_27_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram778_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram780_run0 : Option (Grid 12) := box12112_27_gram780_run0Rows.map Grid.ofRows
private theorem box12112_27_gram780_run0_eq : (box12112_27_gram778_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram780_run0 := by decide +kernel

private theorem box12112_27_gram780_run : box12112_27_gram778_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram780_run0 :=
  box12112_27_gram780_run0_eq

def box12112_27_gram780 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram780_checked : box12112_27_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram778_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram780_run (by decide +kernel)

def box12112_27_gram778 : Tree 12 := .split 6 0xb263b372b263b3727285b263 2 3 (59183619265019) box12112_27_gram779 box12112_27_gram780
private theorem box12112_27_gram778_checked : box12112_27_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram776_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram778_run box12112_27_gram778_left_eq box12112_27_gram778_right_eq box12112_27_gram779_checked box12112_27_gram780_checked

def box12112_27_gram776 : Tree 12 := .split 0 0x0 2 8 (-152481891742646) box12112_27_gram777 box12112_27_gram778
private theorem box12112_27_gram776_checked : box12112_27_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram772_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram776_run box12112_27_gram776_left_eq box12112_27_gram776_right_eq box12112_27_gram777_checked box12112_27_gram778_checked

def box12112_27_gram772 : Tree 12 := .split 11 0x72857521728592717521728371838152813251322130 3 6 (55861298599161) box12112_27_gram773 box12112_27_gram776
private theorem box12112_27_gram772_checked : box12112_27_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram771_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram772_run box12112_27_gram772_left_eq box12112_27_gram772_right_eq box12112_27_gram773_checked box12112_27_gram776_checked

private def box12112_27_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram771_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram781_run0 : Option (Grid 12) := box12112_27_gram781_run0Rows.map Grid.ofRows
private theorem box12112_27_gram781_run0_eq : (box12112_27_gram771_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram781_run0 := by decide +kernel

private theorem box12112_27_gram781_run : box12112_27_gram771_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram781_run0 :=
  box12112_27_gram781_run0_eq

def box12112_27_gram781 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram781_checked : box12112_27_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram771_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram781_run (by decide +kernel)

def box12112_27_gram771 : Tree 12 := .split 1 0xb162 2 3 (65374326170382) box12112_27_gram772 box12112_27_gram781
private theorem box12112_27_gram771_checked : box12112_27_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram770_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram771_run box12112_27_gram771_left_eq box12112_27_gram771_right_eq box12112_27_gram772_checked box12112_27_gram781_checked

private def box12112_27_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram770_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_27_gram782_run0 : Option (Grid 12) := box12112_27_gram782_run0Rows.map Grid.ofRows
private theorem box12112_27_gram782_run0_eq : (box12112_27_gram770_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_27_gram782_run0 := by decide +kernel

private theorem box12112_27_gram782_run : box12112_27_gram770_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_27_gram782_run0 :=
  box12112_27_gram782_run0_eq

private def box12112_27_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram782_run0 0 0 2 3 (65374326170382) false).map Grid.toRows)
private def box12112_27_gram782_left : Option (Grid 12) := box12112_27_gram782_leftRows.map Grid.ofRows
private theorem box12112_27_gram782_left_eq : splitChild? row12112Orientation.signs box12112_27_gram782_run0 0 0 2 3 (65374326170382) false = box12112_27_gram782_left := by decide +kernel

private def box12112_27_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram782_run0 0 0 2 3 (65374326170382) true).map Grid.toRows)
private def box12112_27_gram782_right : Option (Grid 12) := box12112_27_gram782_rightRows.map Grid.ofRows
private theorem box12112_27_gram782_right_eq : splitChild? row12112Orientation.signs box12112_27_gram782_run0 0 0 2 3 (65374326170382) true = box12112_27_gram782_right := by decide +kernel

private def box12112_27_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram782_left.bind (run row12112Orientation.signs 8 0x92717283b16291626132513292712130))).map Grid.toRows)
private def box12112_27_gram783_run0 : Option (Grid 12) := box12112_27_gram783_run0Rows.map Grid.ofRows
private theorem box12112_27_gram783_run0_eq : (box12112_27_gram782_left.bind (run row12112Orientation.signs 8 0x92717283b16291626132513292712130)) = box12112_27_gram783_run0 := by decide +kernel

private theorem box12112_27_gram783_run : box12112_27_gram782_left.bind (run row12112Orientation.signs 8 0x92717283b16291626132513292712130) = box12112_27_gram783_run0 :=
  box12112_27_gram783_run0_eq

private def box12112_27_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram783_run0 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram783_left : Option (Grid 12) := box12112_27_gram783_leftRows.map Grid.ofRows
private theorem box12112_27_gram783_left_eq : splitChild? row12112Orientation.signs box12112_27_gram783_run0 0 0 3 6 (55861298599161) false = box12112_27_gram783_left := by decide +kernel

private def box12112_27_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram783_run0 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram783_right : Option (Grid 12) := box12112_27_gram783_rightRows.map Grid.ofRows
private theorem box12112_27_gram783_right_eq : splitChild? row12112Orientation.signs box12112_27_gram783_run0 0 0 3 6 (55861298599161) true = box12112_27_gram783_right := by decide +kernel

private def box12112_27_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram783_left.bind (run row12112Orientation.signs 3 0x728575637683))).map Grid.toRows)
private def box12112_27_gram784_run0 : Option (Grid 12) := box12112_27_gram784_run0Rows.map Grid.ofRows
private theorem box12112_27_gram784_run0_eq : (box12112_27_gram783_left.bind (run row12112Orientation.signs 3 0x728575637683)) = box12112_27_gram784_run0 := by decide +kernel

private theorem box12112_27_gram784_run : box12112_27_gram783_left.bind (run row12112Orientation.signs 3 0x728575637683) = box12112_27_gram784_run0 :=
  box12112_27_gram784_run0_eq

private def box12112_27_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram784_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram784_left : Option (Grid 12) := box12112_27_gram784_leftRows.map Grid.ofRows
private theorem box12112_27_gram784_left_eq : splitChild? row12112Orientation.signs box12112_27_gram784_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram784_left := by decide +kernel

private def box12112_27_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram784_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram784_right : Option (Grid 12) := box12112_27_gram784_rightRows.map Grid.ofRows
private theorem box12112_27_gram784_right_eq : splitChild? row12112Orientation.signs box12112_27_gram784_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram784_right := by decide +kernel

private def box12112_27_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram784_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3727285b263b372752171327285b26375217283))).map Grid.toRows)
private def box12112_27_gram785_run0 : Option (Grid 12) := box12112_27_gram785_run0Rows.map Grid.ofRows
private theorem box12112_27_gram785_run0_eq : (box12112_27_gram784_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3727285b263b372752171327285b26375217283)) = box12112_27_gram785_run0 := by decide +kernel

private theorem box12112_27_gram785_run : box12112_27_gram784_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b3727285b263b372752171327285b26375217283) = box12112_27_gram785_run0 :=
  box12112_27_gram785_run0_eq

private def box12112_27_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram785_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram785_left : Option (Grid 12) := box12112_27_gram785_leftRows.map Grid.ofRows
private theorem box12112_27_gram785_left_eq : splitChild? row12112Orientation.signs box12112_27_gram785_run0 0 0 2 3 (59183619265019) false = box12112_27_gram785_left := by decide +kernel

private def box12112_27_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram785_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram785_right : Option (Grid 12) := box12112_27_gram785_rightRows.map Grid.ofRows
private theorem box12112_27_gram785_right_eq : splitChild? row12112Orientation.signs box12112_27_gram785_run0 0 0 2 3 (59183619265019) true = box12112_27_gram785_right := by decide +kernel

private def box12112_27_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram785_left.bind (run row12112Orientation.signs 18 0x51bab1a5b563b372a152a2b1b321b1a5a194b563b263b37291626532b132613251322130))).map Grid.toRows)
private def box12112_27_gram786_run0 : Option (Grid 12) := box12112_27_gram786_run0Rows.map Grid.ofRows
private theorem box12112_27_gram786_run0_eq : (box12112_27_gram785_left.bind (run row12112Orientation.signs 18 0x51bab1a5b563b372a152a2b1b321b1a5a194b563b263b37291626532b132613251322130)) = box12112_27_gram786_run0 := by decide +kernel

private theorem box12112_27_gram786_run : box12112_27_gram785_left.bind (run row12112Orientation.signs 18 0x51bab1a5b563b372a152a2b1b321b1a5a194b563b263b37291626532b132613251322130) = box12112_27_gram786_run0 :=
  box12112_27_gram786_run0_eq

def box12112_27_gram786 : Tree 12 := .close 18 0x51bab1a5b563b372a152a2b1b321b1a5a194b563b263b37291626532b132613251322130
private theorem box12112_27_gram786_checked : box12112_27_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram785_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram786_run (by decide +kernel)

private def box12112_27_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram785_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b132813251322130))).map Grid.toRows)
private def box12112_27_gram787_run0 : Option (Grid 12) := box12112_27_gram787_run0Rows.map Grid.ofRows
private theorem box12112_27_gram787_run0_eq : (box12112_27_gram785_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b132813251322130)) = box12112_27_gram787_run0 := by decide +kernel

private theorem box12112_27_gram787_run : box12112_27_gram785_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b132813251322130) = box12112_27_gram787_run0 :=
  box12112_27_gram787_run0_eq

def box12112_27_gram787 : Tree 12 := .close 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b132813251322130
private theorem box12112_27_gram787_checked : box12112_27_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram785_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram787_run (by decide +kernel)

def box12112_27_gram785 : Tree 12 := .split 15 0xb263b372b263b372b263b3727285b263b372752171327285b26375217283 2 3 (59183619265019) box12112_27_gram786 box12112_27_gram787
private theorem box12112_27_gram785_checked : box12112_27_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram784_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram785_run box12112_27_gram785_left_eq box12112_27_gram785_right_eq box12112_27_gram786_checked box12112_27_gram787_checked

private def box12112_27_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram784_right.bind (run row12112Orientation.signs 7 0xb263b372b263b3727283b2635382))).map Grid.toRows)
private def box12112_27_gram788_run0 : Option (Grid 12) := box12112_27_gram788_run0Rows.map Grid.ofRows
private theorem box12112_27_gram788_run0_eq : (box12112_27_gram784_right.bind (run row12112Orientation.signs 7 0xb263b372b263b3727283b2635382)) = box12112_27_gram788_run0 := by decide +kernel

private theorem box12112_27_gram788_run : box12112_27_gram784_right.bind (run row12112Orientation.signs 7 0xb263b372b263b3727283b2635382) = box12112_27_gram788_run0 :=
  box12112_27_gram788_run0_eq

private def box12112_27_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram788_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram788_left : Option (Grid 12) := box12112_27_gram788_leftRows.map Grid.ofRows
private theorem box12112_27_gram788_left_eq : splitChild? row12112Orientation.signs box12112_27_gram788_run0 0 0 2 3 (59183619265019) false = box12112_27_gram788_left := by decide +kernel

private def box12112_27_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram788_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram788_right : Option (Grid 12) := box12112_27_gram788_rightRows.map Grid.ofRows
private theorem box12112_27_gram788_right_eq : splitChild? row12112Orientation.signs box12112_27_gram788_run0 0 0 2 3 (59183619265019) true = box12112_27_gram788_right := by decide +kernel

private def box12112_27_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram788_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130))).map Grid.toRows)
private def box12112_27_gram789_run0 : Option (Grid 12) := box12112_27_gram789_run0Rows.map Grid.ofRows
private theorem box12112_27_gram789_run0_eq : (box12112_27_gram788_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130)) = box12112_27_gram789_run0 := by decide +kernel

private theorem box12112_27_gram789_run : box12112_27_gram788_left.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130) = box12112_27_gram789_run0 :=
  box12112_27_gram789_run0_eq

def box12112_27_gram789 : Tree 12 := .close 9 0xb1a5a194b56391626532b132613251322130
private theorem box12112_27_gram789_checked : box12112_27_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram788_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram789_run (by decide +kernel)

private def box12112_27_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram788_right.bind (run row12112Orientation.signs 10 0xb1a5a194b563538291626532b132613251322130))).map Grid.toRows)
private def box12112_27_gram790_run0 : Option (Grid 12) := box12112_27_gram790_run0Rows.map Grid.ofRows
private theorem box12112_27_gram790_run0_eq : (box12112_27_gram788_right.bind (run row12112Orientation.signs 10 0xb1a5a194b563538291626532b132613251322130)) = box12112_27_gram790_run0 := by decide +kernel

private theorem box12112_27_gram790_run : box12112_27_gram788_right.bind (run row12112Orientation.signs 10 0xb1a5a194b563538291626532b132613251322130) = box12112_27_gram790_run0 :=
  box12112_27_gram790_run0_eq

def box12112_27_gram790 : Tree 12 := .close 10 0xb1a5a194b563538291626532b132613251322130
private theorem box12112_27_gram790_checked : box12112_27_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram788_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram790_run (by decide +kernel)

def box12112_27_gram788 : Tree 12 := .split 7 0xb263b372b263b3727283b2635382 2 3 (59183619265019) box12112_27_gram789 box12112_27_gram790
private theorem box12112_27_gram788_checked : box12112_27_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram784_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram788_run box12112_27_gram788_left_eq box12112_27_gram788_right_eq box12112_27_gram789_checked box12112_27_gram790_checked

def box12112_27_gram784 : Tree 12 := .split 3 0x728575637683 2 8 (-129890654105475) box12112_27_gram785 box12112_27_gram788
private theorem box12112_27_gram784_checked : box12112_27_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram783_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram784_run box12112_27_gram784_left_eq box12112_27_gram784_right_eq box12112_27_gram785_checked box12112_27_gram788_checked

private def box12112_27_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram783_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b37272857563b2637263b3727285a19476837563b263916265326132))).map Grid.toRows)
private def box12112_27_gram791_run0 : Option (Grid 12) := box12112_27_gram791_run0Rows.map Grid.ofRows
private theorem box12112_27_gram791_run0_eq : (box12112_27_gram783_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b37272857563b2637263b3727285a19476837563b263916265326132)) = box12112_27_gram791_run0 := by decide +kernel

private theorem box12112_27_gram791_run : box12112_27_gram783_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b37272857563b2637263b3727285a19476837563b263916265326132) = box12112_27_gram791_run0 :=
  box12112_27_gram791_run0_eq

private def box12112_27_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram791_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram791_left : Option (Grid 12) := box12112_27_gram791_leftRows.map Grid.ofRows
private theorem box12112_27_gram791_left_eq : splitChild? row12112Orientation.signs box12112_27_gram791_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram791_left := by decide +kernel

private def box12112_27_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram791_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram791_right : Option (Grid 12) := box12112_27_gram791_rightRows.map Grid.ofRows
private theorem box12112_27_gram791_right_eq : splitChild? row12112Orientation.signs box12112_27_gram791_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram791_right := by decide +kernel

private def box12112_27_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram791_left.bind (run row12112Orientation.signs 8 0xb3727285b263b3727521713272857283))).map Grid.toRows)
private def box12112_27_gram792_run0 : Option (Grid 12) := box12112_27_gram792_run0Rows.map Grid.ofRows
private theorem box12112_27_gram792_run0_eq : (box12112_27_gram791_left.bind (run row12112Orientation.signs 8 0xb3727285b263b3727521713272857283)) = box12112_27_gram792_run0 := by decide +kernel

private theorem box12112_27_gram792_run : box12112_27_gram791_left.bind (run row12112Orientation.signs 8 0xb3727285b263b3727521713272857283) = box12112_27_gram792_run0 :=
  box12112_27_gram792_run0_eq

private def box12112_27_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram792_run0 0 0 2 3 (59183619265019) false).map Grid.toRows)
private def box12112_27_gram792_left : Option (Grid 12) := box12112_27_gram792_leftRows.map Grid.ofRows
private theorem box12112_27_gram792_left_eq : splitChild? row12112Orientation.signs box12112_27_gram792_run0 0 0 2 3 (59183619265019) false = box12112_27_gram792_left := by decide +kernel

private def box12112_27_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram792_run0 0 0 2 3 (59183619265019) true).map Grid.toRows)
private def box12112_27_gram792_right : Option (Grid 12) := box12112_27_gram792_rightRows.map Grid.ofRows
private theorem box12112_27_gram792_right_eq : splitChild? row12112Orientation.signs box12112_27_gram792_run0 0 0 2 3 (59183619265019) true = box12112_27_gram792_right := by decide +kernel

private def box12112_27_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram792_left.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b37291626532b132613251322130))).map Grid.toRows)
private def box12112_27_gram793_run0 : Option (Grid 12) := box12112_27_gram793_run0Rows.map Grid.ofRows
private theorem box12112_27_gram793_run0_eq : (box12112_27_gram792_left.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b37291626532b132613251322130)) = box12112_27_gram793_run0 := by decide +kernel

private theorem box12112_27_gram793_run : box12112_27_gram792_left.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a194b563b37291626532b132613251322130) = box12112_27_gram793_run0 :=
  box12112_27_gram793_run0_eq

def box12112_27_gram793 : Tree 12 := .close 15 0xb1a2a152a2b1a25151bab1a5a194b563b37291626532b132613251322130
private theorem box12112_27_gram793_checked : box12112_27_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram792_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram793_run (by decide +kernel)

private def box12112_27_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram792_right.bind (run row12112Orientation.signs 17 0x51bab563b372a152a2b1b321b1a5a1947283b563b26391626532b132613251322130))).map Grid.toRows)
private def box12112_27_gram794_run0 : Option (Grid 12) := box12112_27_gram794_run0Rows.map Grid.ofRows
private theorem box12112_27_gram794_run0_eq : (box12112_27_gram792_right.bind (run row12112Orientation.signs 17 0x51bab563b372a152a2b1b321b1a5a1947283b563b26391626532b132613251322130)) = box12112_27_gram794_run0 := by decide +kernel

private theorem box12112_27_gram794_run : box12112_27_gram792_right.bind (run row12112Orientation.signs 17 0x51bab563b372a152a2b1b321b1a5a1947283b563b26391626532b132613251322130) = box12112_27_gram794_run0 :=
  box12112_27_gram794_run0_eq

def box12112_27_gram794 : Tree 12 := .close 17 0x51bab563b372a152a2b1b321b1a5a1947283b563b26391626532b132613251322130
private theorem box12112_27_gram794_checked : box12112_27_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram792_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram794_run (by decide +kernel)

def box12112_27_gram792 : Tree 12 := .split 8 0xb3727285b263b3727521713272857283 2 3 (59183619265019) box12112_27_gram793 box12112_27_gram794
private theorem box12112_27_gram792_checked : box12112_27_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram791_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram792_run box12112_27_gram792_left_eq box12112_27_gram792_right_eq box12112_27_gram793_checked box12112_27_gram794_checked

private def box12112_27_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram791_right.bind (run row12112Orientation.signs 32 0x312021b7b1a4a1547183b4a2a15281525432a2b142b154614251532151ba5496b563b26343b2b372a152b132813264514251a2b854969586a8b5b863b563b2638163b372b83286328673b263b37276326532513242857283b2635382b372))).map Grid.toRows)
private def box12112_27_gram795_run0 : Option (Grid 12) := box12112_27_gram795_run0Rows.map Grid.ofRows
private theorem box12112_27_gram795_run0_eq : (box12112_27_gram791_right.bind (run row12112Orientation.signs 32 0x312021b7b1a4a1547183b4a2a15281525432a2b142b154614251532151ba5496b563b26343b2b372a152b132813264514251a2b854969586a8b5b863b563b2638163b372b83286328673b263b37276326532513242857283b2635382b372)) = box12112_27_gram795_run0 := by decide +kernel

private def box12112_27_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram795_run0.bind (run row12112Orientation.signs 15 0x312021b7b1a4a1547183b4a2a15281525432a2b142b154614251532151ba))).map Grid.toRows)
private def box12112_27_gram795_run32 : Option (Grid 12) := box12112_27_gram795_run32Rows.map Grid.ofRows
private theorem box12112_27_gram795_run32_eq : (box12112_27_gram795_run0.bind (run row12112Orientation.signs 15 0x312021b7b1a4a1547183b4a2a15281525432a2b142b154614251532151ba)) = box12112_27_gram795_run32 := by decide +kernel

private theorem box12112_27_gram795_run : box12112_27_gram791_right.bind (run row12112Orientation.signs 47 0x312021b7b1a4a1547183b4a2a15281525432a2b142b154614251532151ba5496b563b26343b2b372a152b132813264514251a2b854969586a8b5b863b563b2638163b372b83286328673b263b37276326532513242857283b2635382b372) = box12112_27_gram795_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x312021b7b1a4a1547183b4a2a15281525432a2b142b154614251532151ba5496b563b26343b2b372a152b132813264514251a2b854969586a8b5b863b563b2638163b372b83286328673b263b37276326532513242857283b2635382b372 box12112_27_gram795_run0_eq (box12112_27_gram795_run32_eq)

def box12112_27_gram795 : Tree 12 := .close 47 0x312021b7b1a4a1547183b4a2a15281525432a2b142b154614251532151ba5496b563b26343b2b372a152b132813264514251a2b854969586a8b5b863b563b2638163b372b83286328673b263b37276326532513242857283b2635382b372
private theorem box12112_27_gram795_checked : box12112_27_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram791_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram795_run (by decide +kernel)

def box12112_27_gram791 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b37272857563b2637263b3727285a19476837563b263916265326132 2 8 (-129890654105475) box12112_27_gram792 box12112_27_gram795
private theorem box12112_27_gram791_checked : box12112_27_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram783_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram791_run box12112_27_gram791_left_eq box12112_27_gram791_right_eq box12112_27_gram792_checked box12112_27_gram795_checked

def box12112_27_gram783 : Tree 12 := .split 8 0x92717283b16291626132513292712130 3 6 (55861298599161) box12112_27_gram784 box12112_27_gram791
private theorem box12112_27_gram783_checked : box12112_27_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram782_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram783_run box12112_27_gram783_left_eq box12112_27_gram783_right_eq box12112_27_gram784_checked box12112_27_gram791_checked

private def box12112_27_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram782_right.bind (run row12112Orientation.signs 14 0x728592717521728575214210728371834253b1628152813251322130))).map Grid.toRows)
private def box12112_27_gram796_run0 : Option (Grid 12) := box12112_27_gram796_run0Rows.map Grid.ofRows
private theorem box12112_27_gram796_run0_eq : (box12112_27_gram782_right.bind (run row12112Orientation.signs 14 0x728592717521728575214210728371834253b1628152813251322130)) = box12112_27_gram796_run0 := by decide +kernel

private theorem box12112_27_gram796_run : box12112_27_gram782_right.bind (run row12112Orientation.signs 14 0x728592717521728575214210728371834253b1628152813251322130) = box12112_27_gram796_run0 :=
  box12112_27_gram796_run0_eq

private def box12112_27_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram796_run0 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram796_left : Option (Grid 12) := box12112_27_gram796_leftRows.map Grid.ofRows
private theorem box12112_27_gram796_left_eq : splitChild? row12112Orientation.signs box12112_27_gram796_run0 0 0 3 6 (55861298599161) false = box12112_27_gram796_left := by decide +kernel

private def box12112_27_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram796_run0 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram796_right : Option (Grid 12) := box12112_27_gram796_rightRows.map Grid.ofRows
private theorem box12112_27_gram796_right_eq : splitChild? row12112Orientation.signs box12112_27_gram796_run0 0 0 3 6 (55861298599161) true = box12112_27_gram796_right := by decide +kernel

private def box12112_27_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram796_left.bind (run row12112Orientation.signs 5 0xb263b372b26393626032))).map Grid.toRows)
private def box12112_27_gram797_run0 : Option (Grid 12) := box12112_27_gram797_run0Rows.map Grid.ofRows
private theorem box12112_27_gram797_run0_eq : (box12112_27_gram796_left.bind (run row12112Orientation.signs 5 0xb263b372b26393626032)) = box12112_27_gram797_run0 := by decide +kernel

private theorem box12112_27_gram797_run : box12112_27_gram796_left.bind (run row12112Orientation.signs 5 0xb263b372b26393626032) = box12112_27_gram797_run0 :=
  box12112_27_gram797_run0_eq

private def box12112_27_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram797_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram797_left : Option (Grid 12) := box12112_27_gram797_leftRows.map Grid.ofRows
private theorem box12112_27_gram797_left_eq : splitChild? row12112Orientation.signs box12112_27_gram797_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram797_left := by decide +kernel

private def box12112_27_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram797_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram797_right : Option (Grid 12) := box12112_27_gram797_rightRows.map Grid.ofRows
private theorem box12112_27_gram797_right_eq : splitChild? row12112Orientation.signs box12112_27_gram797_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram797_right := by decide +kernel

private def box12112_27_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram797_left.bind (run row12112Orientation.signs 32 0xb241b421b194b26342636453b972b372b172b432927142514321b980421054ba4296b563b263b063b372b4324031432164304210b263b372903140314321928672858673b263b372763265324391728391837183b26342535382b372815286328132))).map Grid.toRows)
private def box12112_27_gram798_run0 : Option (Grid 12) := box12112_27_gram798_run0Rows.map Grid.ofRows
private theorem box12112_27_gram798_run0_eq : (box12112_27_gram797_left.bind (run row12112Orientation.signs 32 0xb241b421b194b26342636453b972b372b172b432927142514321b980421054ba4296b563b263b063b372b4324031432164304210b263b372903140314321928672858673b263b372763265324391728391837183b26342535382b372815286328132)) = box12112_27_gram798_run0 := by decide +kernel

private def box12112_27_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram798_run0.bind (run row12112Orientation.signs 17 0xb241b421b194b26342636453b972b372b172b432927142514321b980421054ba4296))).map Grid.toRows)
private def box12112_27_gram798_run32 : Option (Grid 12) := box12112_27_gram798_run32Rows.map Grid.ofRows
private theorem box12112_27_gram798_run32_eq : (box12112_27_gram798_run0.bind (run row12112Orientation.signs 17 0xb241b421b194b26342636453b972b372b172b432927142514321b980421054ba4296)) = box12112_27_gram798_run32 := by decide +kernel

private theorem box12112_27_gram798_run : box12112_27_gram797_left.bind (run row12112Orientation.signs 49 0xb241b421b194b26342636453b972b372b172b432927142514321b980421054ba4296b563b263b063b372b4324031432164304210b263b372903140314321928672858673b263b372763265324391728391837183b26342535382b372815286328132) = box12112_27_gram798_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb241b421b194b26342636453b972b372b172b432927142514321b980421054ba4296b563b263b063b372b4324031432164304210b263b372903140314321928672858673b263b372763265324391728391837183b26342535382b372815286328132 box12112_27_gram798_run0_eq (box12112_27_gram798_run32_eq)

def box12112_27_gram798 : Tree 12 := .close 49 0xb241b421b194b26342636453b972b372b172b432927142514321b980421054ba4296b563b263b063b372b4324031432164304210b263b372903140314321928672858673b263b372763265324391728391837183b26342535382b372815286328132
private theorem box12112_27_gram798_checked : box12112_27_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram797_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram798_run (by decide +kernel)

private def box12112_27_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram797_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b37240317285b263b37243917521728591837183b263b37281528132))).map Grid.toRows)
private def box12112_27_gram799_run0 : Option (Grid 12) := box12112_27_gram799_run0Rows.map Grid.ofRows
private theorem box12112_27_gram799_run0_eq : (box12112_27_gram797_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b37240317285b263b37243917521728591837183b263b37281528132)) = box12112_27_gram799_run0 := by decide +kernel

private theorem box12112_27_gram799_run : box12112_27_gram797_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b37240317285b263b37243917521728591837183b263b37281528132) = box12112_27_gram799_run0 :=
  box12112_27_gram799_run0_eq

private def box12112_27_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram799_run0 0 0 2 3 (71565033075745) false).map Grid.toRows)
private def box12112_27_gram799_left : Option (Grid 12) := box12112_27_gram799_leftRows.map Grid.ofRows
private theorem box12112_27_gram799_left_eq : splitChild? row12112Orientation.signs box12112_27_gram799_run0 0 0 2 3 (71565033075745) false = box12112_27_gram799_left := by decide +kernel

private def box12112_27_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram799_run0 0 0 2 3 (71565033075745) true).map Grid.toRows)
private def box12112_27_gram799_right : Option (Grid 12) := box12112_27_gram799_rightRows.map Grid.ofRows
private theorem box12112_27_gram799_right_eq : splitChild? row12112Orientation.signs box12112_27_gram799_run0 0 0 2 3 (71565033075745) true = box12112_27_gram799_right := by decide +kernel

private def box12112_27_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram799_left.bind (run row12112Orientation.signs 26 0x42b3b463b2634263b37243616451435154bab4324321b563b2634253b37243915461b263b3729362916265326132513292712130))).map Grid.toRows)
private def box12112_27_gram800_run0 : Option (Grid 12) := box12112_27_gram800_run0Rows.map Grid.ofRows
private theorem box12112_27_gram800_run0_eq : (box12112_27_gram799_left.bind (run row12112Orientation.signs 26 0x42b3b463b2634263b37243616451435154bab4324321b563b2634253b37243915461b263b3729362916265326132513292712130)) = box12112_27_gram800_run0 := by decide +kernel

private theorem box12112_27_gram800_run : box12112_27_gram799_left.bind (run row12112Orientation.signs 26 0x42b3b463b2634263b37243616451435154bab4324321b563b2634253b37243915461b263b3729362916265326132513292712130) = box12112_27_gram800_run0 :=
  box12112_27_gram800_run0_eq

def box12112_27_gram800 : Tree 12 := .close 26 0x42b3b463b2634263b37243616451435154bab4324321b563b2634253b37243915461b263b3729362916265326132513292712130
private theorem box12112_27_gram800_checked : box12112_27_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram799_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram800_run (by decide +kernel)

private def box12112_27_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram799_right.bind (run row12112Orientation.signs 32 0xb632b241b4214230421042964096b263b372b172b432907164514031432154ba9783b563b2637063b37293627632b432439192714210728391837183b2634253b3729362906281526532813261325132603292712130))).map Grid.toRows)
private def box12112_27_gram801_run0 : Option (Grid 12) := box12112_27_gram801_run0Rows.map Grid.ofRows
private theorem box12112_27_gram801_run0_eq : (box12112_27_gram799_right.bind (run row12112Orientation.signs 32 0xb632b241b4214230421042964096b263b372b172b432907164514031432154ba9783b563b2637063b37293627632b432439192714210728391837183b2634253b3729362906281526532813261325132603292712130)) = box12112_27_gram801_run0 := by decide +kernel

private def box12112_27_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram801_run0.bind (run row12112Orientation.signs 11 0xb632b241b4214230421042964096b263b372b172b432))).map Grid.toRows)
private def box12112_27_gram801_run32 : Option (Grid 12) := box12112_27_gram801_run32Rows.map Grid.ofRows
private theorem box12112_27_gram801_run32_eq : (box12112_27_gram801_run0.bind (run row12112Orientation.signs 11 0xb632b241b4214230421042964096b263b372b172b432)) = box12112_27_gram801_run32 := by decide +kernel

private theorem box12112_27_gram801_run : box12112_27_gram799_right.bind (run row12112Orientation.signs 43 0xb632b241b4214230421042964096b263b372b172b432907164514031432154ba9783b563b2637063b37293627632b432439192714210728391837183b2634253b3729362906281526532813261325132603292712130) = box12112_27_gram801_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb632b241b4214230421042964096b263b372b172b432907164514031432154ba9783b563b2637063b37293627632b432439192714210728391837183b2634253b3729362906281526532813261325132603292712130 box12112_27_gram801_run0_eq (box12112_27_gram801_run32_eq)

def box12112_27_gram801 : Tree 12 := .close 43 0xb632b241b4214230421042964096b263b372b172b432907164514031432154ba9783b563b2637063b37293627632b432439192714210728391837183b2634253b3729362906281526532813261325132603292712130
private theorem box12112_27_gram801_checked : box12112_27_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram799_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram801_run (by decide +kernel)

def box12112_27_gram799 : Tree 12 := .split 19 0xb263b372b263b372b263b37240317285b263b37243917521728591837183b263b37281528132 2 3 (71565033075745) box12112_27_gram800 box12112_27_gram801
private theorem box12112_27_gram799_checked : box12112_27_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram797_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram799_run box12112_27_gram799_left_eq box12112_27_gram799_right_eq box12112_27_gram800_checked box12112_27_gram801_checked

def box12112_27_gram797 : Tree 12 := .split 5 0xb263b372b26393626032 2 8 (-129890654105475) box12112_27_gram798 box12112_27_gram799
private theorem box12112_27_gram797_checked : box12112_27_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram796_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram797_run box12112_27_gram797_left_eq box12112_27_gram797_right_eq box12112_27_gram798_checked box12112_27_gram799_checked

private def box12112_27_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram796_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b37293629271b263916265326132))).map Grid.toRows)
private def box12112_27_gram802_run0 : Option (Grid 12) := box12112_27_gram802_run0Rows.map Grid.ofRows
private theorem box12112_27_gram802_run0_eq : (box12112_27_gram796_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b37293629271b263916265326132)) = box12112_27_gram802_run0 := by decide +kernel

private theorem box12112_27_gram802_run : box12112_27_gram796_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b37293629271b263916265326132) = box12112_27_gram802_run0 :=
  box12112_27_gram802_run0_eq

private def box12112_27_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram802_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram802_left : Option (Grid 12) := box12112_27_gram802_leftRows.map Grid.ofRows
private theorem box12112_27_gram802_left_eq : splitChild? row12112Orientation.signs box12112_27_gram802_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram802_left := by decide +kernel

private def box12112_27_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram802_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram802_right : Option (Grid 12) := box12112_27_gram802_rightRows.map Grid.ofRows
private theorem box12112_27_gram802_right_eq : splitChild? row12112Orientation.signs box12112_27_gram802_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram802_right := by decide +kernel

private def box12112_27_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram802_left.bind (run row12112Orientation.signs 32 0xb241b4214296b1726451425154bab563b263b372b43243214210b263b3724391403172859183b263b37293624391927175217285728391837183b26342535382b37281528132))).map Grid.toRows)
private def box12112_27_gram803_run0 : Option (Grid 12) := box12112_27_gram803_run0Rows.map Grid.ofRows
private theorem box12112_27_gram803_run0_eq : (box12112_27_gram802_left.bind (run row12112Orientation.signs 32 0xb241b4214296b1726451425154bab563b263b372b43243214210b263b3724391403172859183b263b37293624391927175217285728391837183b26342535382b37281528132)) = box12112_27_gram803_run0 := by decide +kernel

private def box12112_27_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram803_run0.bind (run row12112Orientation.signs 3 0xb241b4214296))).map Grid.toRows)
private def box12112_27_gram803_run32 : Option (Grid 12) := box12112_27_gram803_run32Rows.map Grid.ofRows
private theorem box12112_27_gram803_run32_eq : (box12112_27_gram803_run0.bind (run row12112Orientation.signs 3 0xb241b4214296)) = box12112_27_gram803_run32 := by decide +kernel

private theorem box12112_27_gram803_run : box12112_27_gram802_left.bind (run row12112Orientation.signs 35 0xb241b4214296b1726451425154bab563b263b372b43243214210b263b3724391403172859183b263b37293624391927175217285728391837183b26342535382b37281528132) = box12112_27_gram803_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb241b4214296b1726451425154bab563b263b372b43243214210b263b3724391403172859183b263b37293624391927175217285728391837183b26342535382b37281528132 box12112_27_gram803_run0_eq (box12112_27_gram803_run32_eq)

def box12112_27_gram803 : Tree 12 := .close 35 0xb241b4214296b1726451425154bab563b263b372b43243214210b263b3724391403172859183b263b37293624391927175217285728391837183b26342535382b37281528132
private theorem box12112_27_gram803_checked : box12112_27_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram802_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram803_run (by decide +kernel)

private def box12112_27_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram802_right.bind (run row12112Orientation.signs 13 0xb263b3724031b263b37243917285b263b3727521728571838152))).map Grid.toRows)
private def box12112_27_gram804_run0 : Option (Grid 12) := box12112_27_gram804_run0Rows.map Grid.ofRows
private theorem box12112_27_gram804_run0_eq : (box12112_27_gram802_right.bind (run row12112Orientation.signs 13 0xb263b3724031b263b37243917285b263b3727521728571838152)) = box12112_27_gram804_run0 := by decide +kernel

private theorem box12112_27_gram804_run : box12112_27_gram802_right.bind (run row12112Orientation.signs 13 0xb263b3724031b263b37243917285b263b3727521728571838152) = box12112_27_gram804_run0 :=
  box12112_27_gram804_run0_eq

private def box12112_27_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram804_run0 0 0 2 3 (71565033075745) false).map Grid.toRows)
private def box12112_27_gram804_left : Option (Grid 12) := box12112_27_gram804_leftRows.map Grid.ofRows
private theorem box12112_27_gram804_left_eq : splitChild? row12112Orientation.signs box12112_27_gram804_run0 0 0 2 3 (71565033075745) false = box12112_27_gram804_left := by decide +kernel

private def box12112_27_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram804_run0 0 0 2 3 (71565033075745) true).map Grid.toRows)
private def box12112_27_gram804_right : Option (Grid 12) := box12112_27_gram804_rightRows.map Grid.ofRows
private theorem box12112_27_gram804_right_eq : splitChild? row12112Orientation.signs box12112_27_gram804_run0 0 0 2 3 (71565033075745) true = box12112_27_gram804_right := by decide +kernel

private def box12112_27_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram804_left.bind (run row12112Orientation.signs 32 0xb24142104296b1a4b263b372a152b432b132a2b164514031432154bab1a5b563b2634253b372b432b132439154614210a1947283b263b372936291626532613251322130))).map Grid.toRows)
private def box12112_27_gram805_run0 : Option (Grid 12) := box12112_27_gram805_run0Rows.map Grid.ofRows
private theorem box12112_27_gram805_run0_eq : (box12112_27_gram804_left.bind (run row12112Orientation.signs 32 0xb24142104296b1a4b263b372a152b432b132a2b164514031432154bab1a5b563b2634253b372b432b132439154614210a1947283b263b372936291626532613251322130)) = box12112_27_gram805_run0 := by decide +kernel

private def box12112_27_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram805_run0.bind (run row12112Orientation.signs 2 0xb2414210))).map Grid.toRows)
private def box12112_27_gram805_run32 : Option (Grid 12) := box12112_27_gram805_run32Rows.map Grid.ofRows
private theorem box12112_27_gram805_run32_eq : (box12112_27_gram805_run0.bind (run row12112Orientation.signs 2 0xb2414210)) = box12112_27_gram805_run32 := by decide +kernel

private theorem box12112_27_gram805_run : box12112_27_gram804_left.bind (run row12112Orientation.signs 34 0xb24142104296b1a4b263b372a152b432b132a2b164514031432154bab1a5b563b2634253b372b432b132439154614210a1947283b263b372936291626532613251322130) = box12112_27_gram805_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb24142104296b1a4b263b372a152b432b132a2b164514031432154bab1a5b563b2634253b372b432b132439154614210a1947283b263b372936291626532613251322130 box12112_27_gram805_run0_eq (box12112_27_gram805_run32_eq)

def box12112_27_gram805 : Tree 12 := .close 34 0xb24142104296b1a4b263b372a152b432b132a2b164514031432154bab1a5b563b2634253b372b432b132439154614210a1947283b263b372936291626532613251322130
private theorem box12112_27_gram805_checked : box12112_27_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram804_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram805_run (by decide +kernel)

private def box12112_27_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram804_right.bind (run row12112Orientation.signs 32 0x21b442b3b46342634361645142514321421054ba4296b43264514031432154bab563b372b172b432439142107283b2634253b3729362916265326132513292712130))).map Grid.toRows)
private def box12112_27_gram806_run0 : Option (Grid 12) := box12112_27_gram806_run0Rows.map Grid.ofRows
private theorem box12112_27_gram806_run0_eq : (box12112_27_gram804_right.bind (run row12112Orientation.signs 32 0x21b442b3b46342634361645142514321421054ba4296b43264514031432154bab563b372b172b432439142107283b2634253b3729362916265326132513292712130)) = box12112_27_gram806_run0 := by decide +kernel

private def box12112_27_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram806_run0.bind (run row12112Orientation.signs 1 0x21b4))).map Grid.toRows)
private def box12112_27_gram806_run32 : Option (Grid 12) := box12112_27_gram806_run32Rows.map Grid.ofRows
private theorem box12112_27_gram806_run32_eq : (box12112_27_gram806_run0.bind (run row12112Orientation.signs 1 0x21b4)) = box12112_27_gram806_run32 := by decide +kernel

private theorem box12112_27_gram806_run : box12112_27_gram804_right.bind (run row12112Orientation.signs 33 0x21b442b3b46342634361645142514321421054ba4296b43264514031432154bab563b372b172b432439142107283b2634253b3729362916265326132513292712130) = box12112_27_gram806_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x21b442b3b46342634361645142514321421054ba4296b43264514031432154bab563b372b172b432439142107283b2634253b3729362916265326132513292712130 box12112_27_gram806_run0_eq (box12112_27_gram806_run32_eq)

def box12112_27_gram806 : Tree 12 := .close 33 0x21b442b3b46342634361645142514321421054ba4296b43264514031432154bab563b372b172b432439142107283b2634253b3729362916265326132513292712130
private theorem box12112_27_gram806_checked : box12112_27_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram804_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram806_run (by decide +kernel)

def box12112_27_gram804 : Tree 12 := .split 13 0xb263b3724031b263b37243917285b263b3727521728571838152 2 3 (71565033075745) box12112_27_gram805 box12112_27_gram806
private theorem box12112_27_gram804_checked : box12112_27_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram802_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram804_run box12112_27_gram804_left_eq box12112_27_gram804_right_eq box12112_27_gram805_checked box12112_27_gram806_checked

def box12112_27_gram802 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b37293629271b263916265326132 2 8 (-129890654105475) box12112_27_gram803 box12112_27_gram804
private theorem box12112_27_gram802_checked : box12112_27_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram796_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram802_run box12112_27_gram802_left_eq box12112_27_gram802_right_eq box12112_27_gram803_checked box12112_27_gram804_checked

def box12112_27_gram796 : Tree 12 := .split 14 0x728592717521728575214210728371834253b1628152813251322130 3 6 (55861298599161) box12112_27_gram797 box12112_27_gram802
private theorem box12112_27_gram796_checked : box12112_27_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram782_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram796_run box12112_27_gram796_left_eq box12112_27_gram796_right_eq box12112_27_gram797_checked box12112_27_gram802_checked

def box12112_27_gram782 : Tree 12 := .split 2 0x91727285 2 3 (65374326170382) box12112_27_gram783 box12112_27_gram796
private theorem box12112_27_gram782_checked : box12112_27_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram770_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram782_run box12112_27_gram782_left_eq box12112_27_gram782_right_eq box12112_27_gram783_checked box12112_27_gram796_checked

def box12112_27_gram770 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-141186272924060) box12112_27_gram771 box12112_27_gram782
theorem box12112_27_gram770_checked : box12112_27_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram736_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram770_run box12112_27_gram770_left_eq box12112_27_gram770_right_eq box12112_27_gram771_checked box12112_27_gram782_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
