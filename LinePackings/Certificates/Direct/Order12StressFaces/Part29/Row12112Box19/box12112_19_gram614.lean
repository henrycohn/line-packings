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
private def box12112_19_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram590_right.bind (run row12112Orientation.signs 2 0x75637683))).map Grid.toRows)
private def box12112_19_gram614_run0 : Option (Grid 12) := box12112_19_gram614_run0Rows.map Grid.ofRows
private theorem box12112_19_gram614_run0_eq : (box12112_19_gram590_right.bind (run row12112Orientation.signs 2 0x75637683)) = box12112_19_gram614_run0 := by decide +kernel

private theorem box12112_19_gram614_run : box12112_19_gram590_right.bind (run row12112Orientation.signs 2 0x75637683) = box12112_19_gram614_run0 :=
  box12112_19_gram614_run0_eq

private def box12112_19_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram614_run0 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram614_left : Option (Grid 12) := box12112_19_gram614_leftRows.map Grid.ofRows
private theorem box12112_19_gram614_left_eq : splitChild? row12112Orientation.signs box12112_19_gram614_run0 0 0 2 8 (-138624396537689) false = box12112_19_gram614_left := by decide +kernel

private def box12112_19_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram614_run0 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram614_right : Option (Grid 12) := box12112_19_gram614_rightRows.map Grid.ofRows
private theorem box12112_19_gram614_right_eq : splitChild? row12112Orientation.signs box12112_19_gram614_run0 0 0 2 8 (-138624396537689) true = box12112_19_gram614_right := by decide +kernel

private theorem box12112_19_gram615_run : box12112_19_gram614_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram614_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram614_left

private def box12112_19_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram614_left 0 0 2 3 (64298977038506) false).map Grid.toRows)
private def box12112_19_gram615_left : Option (Grid 12) := box12112_19_gram615_leftRows.map Grid.ofRows
private theorem box12112_19_gram615_left_eq : splitChild? row12112Orientation.signs box12112_19_gram614_left 0 0 2 3 (64298977038506) false = box12112_19_gram615_left := by decide +kernel

private def box12112_19_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram614_left 0 0 2 3 (64298977038506) true).map Grid.toRows)
private def box12112_19_gram615_right : Option (Grid 12) := box12112_19_gram615_rightRows.map Grid.ofRows
private theorem box12112_19_gram615_right_eq : splitChild? row12112Orientation.signs box12112_19_gram614_left 0 0 2 3 (64298977038506) true = box12112_19_gram615_right := by decide +kernel

private def box12112_19_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram615_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b3727285a194b263b372b263b3729172927175217285b2637521b160728572837183b06381528132513260322130))).map Grid.toRows)
private def box12112_19_gram616_run0 : Option (Grid 12) := box12112_19_gram616_run0Rows.map Grid.ofRows
private theorem box12112_19_gram616_run0_eq : (box12112_19_gram615_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b3727285a194b263b372b263b3729172927175217285b2637521b160728572837183b06381528132513260322130)) = box12112_19_gram616_run0 := by decide +kernel

private theorem box12112_19_gram616_run : box12112_19_gram615_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b3727285a194b263b372b263b3729172927175217285b2637521b160728572837183b06381528132513260322130) = box12112_19_gram616_run0 :=
  box12112_19_gram616_run0_eq

private def box12112_19_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram616_run0 0 0 3 6 (52854312531021) false).map Grid.toRows)
private def box12112_19_gram616_left : Option (Grid 12) := box12112_19_gram616_leftRows.map Grid.ofRows
private theorem box12112_19_gram616_left_eq : splitChild? row12112Orientation.signs box12112_19_gram616_run0 0 0 3 6 (52854312531021) false = box12112_19_gram616_left := by decide +kernel

private def box12112_19_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram616_run0 0 0 3 6 (52854312531021) true).map Grid.toRows)
private def box12112_19_gram616_right : Option (Grid 12) := box12112_19_gram616_rightRows.map Grid.ofRows
private theorem box12112_19_gram616_right_eq : splitChild? row12112Orientation.signs box12112_19_gram616_run0 0 0 3 6 (52854312531021) true = box12112_19_gram616_right := by decide +kernel

private def box12112_19_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram616_left.bind (run row12112Orientation.signs 12 0xb1a2a152a2b1a25151bab1a5a1949183b56393626532b132))).map Grid.toRows)
private def box12112_19_gram617_run0 : Option (Grid 12) := box12112_19_gram617_run0Rows.map Grid.ofRows
private theorem box12112_19_gram617_run0_eq : (box12112_19_gram616_left.bind (run row12112Orientation.signs 12 0xb1a2a152a2b1a25151bab1a5a1949183b56393626532b132)) = box12112_19_gram617_run0 := by decide +kernel

private theorem box12112_19_gram617_run : box12112_19_gram616_left.bind (run row12112Orientation.signs 12 0xb1a2a152a2b1a25151bab1a5a1949183b56393626532b132) = box12112_19_gram617_run0 :=
  box12112_19_gram617_run0_eq

def box12112_19_gram617 : Tree 12 := .close 12 0xb1a2a152a2b1a25151bab1a5a1949183b56393626532b132
private theorem box12112_19_gram617_checked : box12112_19_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram616_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram617_run (by decide +kernel)

private def box12112_19_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram616_right.bind (run row12112Orientation.signs 22 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b3726532b1326132))).map Grid.toRows)
private def box12112_19_gram618_run0 : Option (Grid 12) := box12112_19_gram618_run0Rows.map Grid.ofRows
private theorem box12112_19_gram618_run0_eq : (box12112_19_gram616_right.bind (run row12112Orientation.signs 22 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b3726532b1326132)) = box12112_19_gram618_run0 := by decide +kernel

private theorem box12112_19_gram618_run : box12112_19_gram616_right.bind (run row12112Orientation.signs 22 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b3726532b1326132) = box12112_19_gram618_run0 :=
  box12112_19_gram618_run0_eq

def box12112_19_gram618 : Tree 12 := .close 22 0x51a4a1b2a152a2b15461a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b3726532b1326132
private theorem box12112_19_gram618_checked : box12112_19_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram616_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram618_run (by decide +kernel)

def box12112_19_gram616 : Tree 12 := .split 30 0xb263b372b263b372b263b372b263b3727285a194b263b372b263b3729172927175217285b2637521b160728572837183b06381528132513260322130 3 6 (52854312531021) box12112_19_gram617 box12112_19_gram618
private theorem box12112_19_gram616_checked : box12112_19_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram615_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram616_run box12112_19_gram616_left_eq box12112_19_gram616_right_eq box12112_19_gram617_checked box12112_19_gram618_checked

private def box12112_19_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram615_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram619_run0 : Option (Grid 12) := box12112_19_gram619_run0Rows.map Grid.ofRows
private theorem box12112_19_gram619_run0_eq : (box12112_19_gram615_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram619_run0 := by decide +kernel

private theorem box12112_19_gram619_run : box12112_19_gram615_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram619_run0 :=
  box12112_19_gram619_run0_eq

def box12112_19_gram619 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram619_checked : box12112_19_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram615_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram619_run (by decide +kernel)

def box12112_19_gram615 : Tree 12 := .split 0 0x0 2 3 (64298977038506) box12112_19_gram616 box12112_19_gram619
private theorem box12112_19_gram615_checked : box12112_19_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram614_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram615_run box12112_19_gram615_left_eq box12112_19_gram615_right_eq box12112_19_gram616_checked box12112_19_gram619_checked

private def box12112_19_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram614_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_19_gram620_run0 : Option (Grid 12) := box12112_19_gram620_run0Rows.map Grid.ofRows
private theorem box12112_19_gram620_run0_eq : (box12112_19_gram614_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_19_gram620_run0 := by decide +kernel

private theorem box12112_19_gram620_run : box12112_19_gram614_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_19_gram620_run0 :=
  box12112_19_gram620_run0_eq

private def box12112_19_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram620_run0 0 0 2 3 (64298977038506) false).map Grid.toRows)
private def box12112_19_gram620_left : Option (Grid 12) := box12112_19_gram620_leftRows.map Grid.ofRows
private theorem box12112_19_gram620_left_eq : splitChild? row12112Orientation.signs box12112_19_gram620_run0 0 0 2 3 (64298977038506) false = box12112_19_gram620_left := by decide +kernel

private def box12112_19_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram620_run0 0 0 2 3 (64298977038506) true).map Grid.toRows)
private def box12112_19_gram620_right : Option (Grid 12) := box12112_19_gram620_rightRows.map Grid.ofRows
private theorem box12112_19_gram620_right_eq : splitChild? row12112Orientation.signs box12112_19_gram620_run0 0 0 2 3 (64298977038506) true = box12112_19_gram620_right := by decide +kernel

private def box12112_19_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram620_left.bind (run row12112Orientation.signs 5 0xb1628152513292712130))).map Grid.toRows)
private def box12112_19_gram621_run0 : Option (Grid 12) := box12112_19_gram621_run0Rows.map Grid.ofRows
private theorem box12112_19_gram621_run0_eq : (box12112_19_gram620_left.bind (run row12112Orientation.signs 5 0xb1628152513292712130)) = box12112_19_gram621_run0 := by decide +kernel

private theorem box12112_19_gram621_run : box12112_19_gram620_left.bind (run row12112Orientation.signs 5 0xb1628152513292712130) = box12112_19_gram621_run0 :=
  box12112_19_gram621_run0_eq

private def box12112_19_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram621_run0 0 0 3 6 (52854312531021) false).map Grid.toRows)
private def box12112_19_gram621_left : Option (Grid 12) := box12112_19_gram621_leftRows.map Grid.ofRows
private theorem box12112_19_gram621_left_eq : splitChild? row12112Orientation.signs box12112_19_gram621_run0 0 0 3 6 (52854312531021) false = box12112_19_gram621_left := by decide +kernel

private def box12112_19_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram621_run0 0 0 3 6 (52854312531021) true).map Grid.toRows)
private def box12112_19_gram621_right : Option (Grid 12) := box12112_19_gram621_rightRows.map Grid.ofRows
private theorem box12112_19_gram621_right_eq : splitChild? row12112Orientation.signs box12112_19_gram621_run0 0 0 3 6 (52854312531021) true = box12112_19_gram621_right := by decide +kernel

private def box12112_19_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram621_left.bind (run row12112Orientation.signs 11 0xb263b372b263b3727285a1947563b263916265326132))).map Grid.toRows)
private def box12112_19_gram622_run0 : Option (Grid 12) := box12112_19_gram622_run0Rows.map Grid.ofRows
private theorem box12112_19_gram622_run0_eq : (box12112_19_gram621_left.bind (run row12112Orientation.signs 11 0xb263b372b263b3727285a1947563b263916265326132)) = box12112_19_gram622_run0 := by decide +kernel

private theorem box12112_19_gram622_run : box12112_19_gram621_left.bind (run row12112Orientation.signs 11 0xb263b372b263b3727285a1947563b263916265326132) = box12112_19_gram622_run0 :=
  box12112_19_gram622_run0_eq

private def box12112_19_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram622_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram622_left : Option (Grid 12) := box12112_19_gram622_leftRows.map Grid.ofRows
private theorem box12112_19_gram622_left_eq : splitChild? row12112Orientation.signs box12112_19_gram622_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram622_left := by decide +kernel

private def box12112_19_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram622_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram622_right : Option (Grid 12) := box12112_19_gram622_rightRows.map Grid.ofRows
private theorem box12112_19_gram622_right_eq : splitChild? row12112Orientation.signs box12112_19_gram622_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram622_right := by decide +kernel

private def box12112_19_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram622_left.bind (run row12112Orientation.signs 14 0xb263b372b263b3727285b263b3727521b263b3727132728575217283))).map Grid.toRows)
private def box12112_19_gram623_run0 : Option (Grid 12) := box12112_19_gram623_run0Rows.map Grid.ofRows
private theorem box12112_19_gram623_run0_eq : (box12112_19_gram622_left.bind (run row12112Orientation.signs 14 0xb263b372b263b3727285b263b3727521b263b3727132728575217283)) = box12112_19_gram623_run0 := by decide +kernel

private theorem box12112_19_gram623_run : box12112_19_gram622_left.bind (run row12112Orientation.signs 14 0xb263b372b263b3727285b263b3727521b263b3727132728575217283) = box12112_19_gram623_run0 :=
  box12112_19_gram623_run0_eq

private def box12112_19_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram623_run0 0 0 2 3 (57559367602216) false).map Grid.toRows)
private def box12112_19_gram623_left : Option (Grid 12) := box12112_19_gram623_leftRows.map Grid.ofRows
private theorem box12112_19_gram623_left_eq : splitChild? row12112Orientation.signs box12112_19_gram623_run0 0 0 2 3 (57559367602216) false = box12112_19_gram623_left := by decide +kernel

private def box12112_19_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram623_run0 0 0 2 3 (57559367602216) true).map Grid.toRows)
private def box12112_19_gram623_right : Option (Grid 12) := box12112_19_gram623_rightRows.map Grid.ofRows
private theorem box12112_19_gram623_right_eq : splitChild? row12112Orientation.signs box12112_19_gram623_run0 0 0 2 3 (57559367602216) true = box12112_19_gram623_right := by decide +kernel

private def box12112_19_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram623_left.bind (run row12112Orientation.signs 8 0xb1a5a194b5639162b132613251322130))).map Grid.toRows)
private def box12112_19_gram624_run0 : Option (Grid 12) := box12112_19_gram624_run0Rows.map Grid.ofRows
private theorem box12112_19_gram624_run0_eq : (box12112_19_gram623_left.bind (run row12112Orientation.signs 8 0xb1a5a194b5639162b132613251322130)) = box12112_19_gram624_run0 := by decide +kernel

private theorem box12112_19_gram624_run : box12112_19_gram623_left.bind (run row12112Orientation.signs 8 0xb1a5a194b5639162b132613251322130) = box12112_19_gram624_run0 :=
  box12112_19_gram624_run0_eq

def box12112_19_gram624 : Tree 12 := .close 8 0xb1a5a194b5639162b132613251322130
private theorem box12112_19_gram624_checked : box12112_19_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram623_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram624_run (by decide +kernel)

private def box12112_19_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram623_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563b37293626532b132813251322130))).map Grid.toRows)
private def box12112_19_gram625_run0 : Option (Grid 12) := box12112_19_gram625_run0Rows.map Grid.ofRows
private theorem box12112_19_gram625_run0_eq : (box12112_19_gram623_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563b37293626532b132813251322130)) = box12112_19_gram625_run0 := by decide +kernel

private theorem box12112_19_gram625_run : box12112_19_gram623_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563b37293626532b132813251322130) = box12112_19_gram625_run0 :=
  box12112_19_gram625_run0_eq

def box12112_19_gram625 : Tree 12 := .close 11 0xb1a5a1949183b563b37293626532b132813251322130
private theorem box12112_19_gram625_checked : box12112_19_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram623_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram625_run (by decide +kernel)

def box12112_19_gram623 : Tree 12 := .split 14 0xb263b372b263b3727285b263b3727521b263b3727132728575217283 2 3 (57559367602216) box12112_19_gram624 box12112_19_gram625
private theorem box12112_19_gram623_checked : box12112_19_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram622_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram623_run box12112_19_gram623_left_eq box12112_19_gram623_right_eq box12112_19_gram624_checked box12112_19_gram625_checked

private def box12112_19_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram622_right.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b3726532713251327283b2635382b372))).map Grid.toRows)
private def box12112_19_gram626_run0 : Option (Grid 12) := box12112_19_gram626_run0Rows.map Grid.ofRows
private theorem box12112_19_gram626_run0_eq : (box12112_19_gram622_right.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b3726532713251327283b2635382b372)) = box12112_19_gram626_run0 := by decide +kernel

private theorem box12112_19_gram626_run : box12112_19_gram622_right.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b3726532713251327283b2635382b372) = box12112_19_gram626_run0 :=
  box12112_19_gram626_run0_eq

def box12112_19_gram626 : Tree 12 := .close 12 0x21b7b1a5b563b263b3726532713251327283b2635382b372
private theorem box12112_19_gram626_checked : box12112_19_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram622_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram626_run (by decide +kernel)

def box12112_19_gram622 : Tree 12 := .split 11 0xb263b372b263b3727285a1947563b263916265326132 2 8 (-127148088925997) box12112_19_gram623 box12112_19_gram626
private theorem box12112_19_gram622_checked : box12112_19_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram621_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram622_run box12112_19_gram622_left_eq box12112_19_gram622_right_eq box12112_19_gram623_checked box12112_19_gram626_checked

private def box12112_19_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram621_right.bind (run row12112Orientation.signs 18 0xb263b372b263b37272857563b2637263b3727285a19476837563b2638163916265326132))).map Grid.toRows)
private def box12112_19_gram627_run0 : Option (Grid 12) := box12112_19_gram627_run0Rows.map Grid.ofRows
private theorem box12112_19_gram627_run0_eq : (box12112_19_gram621_right.bind (run row12112Orientation.signs 18 0xb263b372b263b37272857563b2637263b3727285a19476837563b2638163916265326132)) = box12112_19_gram627_run0 := by decide +kernel

private theorem box12112_19_gram627_run : box12112_19_gram621_right.bind (run row12112Orientation.signs 18 0xb263b372b263b37272857563b2637263b3727285a19476837563b2638163916265326132) = box12112_19_gram627_run0 :=
  box12112_19_gram627_run0_eq

private def box12112_19_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram627_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram627_left : Option (Grid 12) := box12112_19_gram627_leftRows.map Grid.ofRows
private theorem box12112_19_gram627_left_eq : splitChild? row12112Orientation.signs box12112_19_gram627_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram627_left := by decide +kernel

private def box12112_19_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram627_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram627_right : Option (Grid 12) := box12112_19_gram627_rightRows.map Grid.ofRows
private theorem box12112_19_gram627_right_eq : splitChild? row12112Orientation.signs box12112_19_gram627_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram627_right := by decide +kernel

private def box12112_19_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram627_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183a1528152a2b151bab1a5b563b372a152b132a2b1b1a5b563b263b3729362a152b132a2b19271b1a5b563b263b372b132713272857283b263b372))).map Grid.toRows)
private def box12112_19_gram628_run0 : Option (Grid 12) := box12112_19_gram628_run0Rows.map Grid.ofRows
private theorem box12112_19_gram628_run0_eq : (box12112_19_gram627_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183a1528152a2b151bab1a5b563b372a152b132a2b1b1a5b563b263b3729362a152b132a2b19271b1a5b563b263b372b132713272857283b263b372)) = box12112_19_gram628_run0 := by decide +kernel

private def box12112_19_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram628_run0.bind (run row12112Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box12112_19_gram628_run32 : Option (Grid 12) := box12112_19_gram628_run32Rows.map Grid.ofRows
private theorem box12112_19_gram628_run32_eq : (box12112_19_gram628_run0.bind (run row12112Orientation.signs 1 0x51ba)) = box12112_19_gram628_run32 := by decide +kernel

private theorem box12112_19_gram628_run : box12112_19_gram627_left.bind (run row12112Orientation.signs 33 0x51bab1a5a1949183a1528152a2b151bab1a5b563b372a152b132a2b1b1a5b563b263b3729362a152b132a2b19271b1a5b563b263b372b132713272857283b263b372) = box12112_19_gram628_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x51bab1a5a1949183a1528152a2b151bab1a5b563b372a152b132a2b1b1a5b563b263b3729362a152b132a2b19271b1a5b563b263b372b132713272857283b263b372 box12112_19_gram628_run0_eq (box12112_19_gram628_run32_eq)

def box12112_19_gram628 : Tree 12 := .close 33 0x51bab1a5a1949183a1528152a2b151bab1a5b563b372a152b132a2b1b1a5b563b263b3729362a152b132a2b19271b1a5b563b263b372b132713272857283b263b372
private theorem box12112_19_gram628_checked : box12112_19_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram627_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram628_run (by decide +kernel)

private def box12112_19_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram627_right.bind (run row12112Orientation.signs 8 0x21b7b1a572837183b563538251828132))).map Grid.toRows)
private def box12112_19_gram629_run0 : Option (Grid 12) := box12112_19_gram629_run0Rows.map Grid.ofRows
private theorem box12112_19_gram629_run0_eq : (box12112_19_gram627_right.bind (run row12112Orientation.signs 8 0x21b7b1a572837183b563538251828132)) = box12112_19_gram629_run0 := by decide +kernel

private theorem box12112_19_gram629_run : box12112_19_gram627_right.bind (run row12112Orientation.signs 8 0x21b7b1a572837183b563538251828132) = box12112_19_gram629_run0 :=
  box12112_19_gram629_run0_eq

def box12112_19_gram629 : Tree 12 := .close 8 0x21b7b1a572837183b563538251828132
private theorem box12112_19_gram629_checked : box12112_19_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram627_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram629_run (by decide +kernel)

def box12112_19_gram627 : Tree 12 := .split 18 0xb263b372b263b37272857563b2637263b3727285a19476837563b2638163916265326132 2 8 (-127148088925997) box12112_19_gram628 box12112_19_gram629
private theorem box12112_19_gram627_checked : box12112_19_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram621_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram627_run box12112_19_gram627_left_eq box12112_19_gram627_right_eq box12112_19_gram628_checked box12112_19_gram629_checked

def box12112_19_gram621 : Tree 12 := .split 5 0xb1628152513292712130 3 6 (52854312531021) box12112_19_gram622 box12112_19_gram627
private theorem box12112_19_gram621_checked : box12112_19_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram620_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram621_run box12112_19_gram621_left_eq box12112_19_gram621_right_eq box12112_19_gram622_checked box12112_19_gram627_checked

private def box12112_19_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram620_right.bind (run row12112Orientation.signs 13 0x72857521728592717521728371834253b1628152813251322130))).map Grid.toRows)
private def box12112_19_gram630_run0 : Option (Grid 12) := box12112_19_gram630_run0Rows.map Grid.ofRows
private theorem box12112_19_gram630_run0_eq : (box12112_19_gram620_right.bind (run row12112Orientation.signs 13 0x72857521728592717521728371834253b1628152813251322130)) = box12112_19_gram630_run0 := by decide +kernel

private theorem box12112_19_gram630_run : box12112_19_gram620_right.bind (run row12112Orientation.signs 13 0x72857521728592717521728371834253b1628152813251322130) = box12112_19_gram630_run0 :=
  box12112_19_gram630_run0_eq

private def box12112_19_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram630_run0 0 0 3 6 (52854312531021) false).map Grid.toRows)
private def box12112_19_gram630_left : Option (Grid 12) := box12112_19_gram630_leftRows.map Grid.ofRows
private theorem box12112_19_gram630_left_eq : splitChild? row12112Orientation.signs box12112_19_gram630_run0 0 0 3 6 (52854312531021) false = box12112_19_gram630_left := by decide +kernel

private def box12112_19_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram630_run0 0 0 3 6 (52854312531021) true).map Grid.toRows)
private def box12112_19_gram630_right : Option (Grid 12) := box12112_19_gram630_rightRows.map Grid.ofRows
private theorem box12112_19_gram630_right_eq : splitChild? row12112Orientation.signs box12112_19_gram630_run0 0 0 3 6 (52854312531021) true = box12112_19_gram630_right := by decide +kernel

private def box12112_19_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram630_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b37293629271b263916265326132))).map Grid.toRows)
private def box12112_19_gram631_run0 : Option (Grid 12) := box12112_19_gram631_run0Rows.map Grid.ofRows
private theorem box12112_19_gram631_run0_eq : (box12112_19_gram630_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b37293629271b263916265326132)) = box12112_19_gram631_run0 := by decide +kernel

private theorem box12112_19_gram631_run : box12112_19_gram630_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b37293629271b263916265326132) = box12112_19_gram631_run0 :=
  box12112_19_gram631_run0_eq

private def box12112_19_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram631_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram631_left : Option (Grid 12) := box12112_19_gram631_leftRows.map Grid.ofRows
private theorem box12112_19_gram631_left_eq : splitChild? row12112Orientation.signs box12112_19_gram631_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram631_left := by decide +kernel

private def box12112_19_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram631_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram631_right : Option (Grid 12) := box12112_19_gram631_rightRows.map Grid.ofRows
private theorem box12112_19_gram631_right_eq : splitChild? row12112Orientation.signs box12112_19_gram631_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram631_right := by decide +kernel

private def box12112_19_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram631_left.bind (run row12112Orientation.signs 32 0x21b7b1a4b263b453b372a152a2b14321421054bab1a5b563b263b372b172b4324391403172859183b263b37293624391927175217285a194728391837183b263b37281528132))).map Grid.toRows)
private def box12112_19_gram632_run0 : Option (Grid 12) := box12112_19_gram632_run0Rows.map Grid.ofRows
private theorem box12112_19_gram632_run0_eq : (box12112_19_gram631_left.bind (run row12112Orientation.signs 32 0x21b7b1a4b263b453b372a152a2b14321421054bab1a5b563b263b372b172b4324391403172859183b263b37293624391927175217285a194728391837183b263b37281528132)) = box12112_19_gram632_run0 := by decide +kernel

private def box12112_19_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram632_run0.bind (run row12112Orientation.signs 3 0x21b7b1a4b263))).map Grid.toRows)
private def box12112_19_gram632_run32 : Option (Grid 12) := box12112_19_gram632_run32Rows.map Grid.ofRows
private theorem box12112_19_gram632_run32_eq : (box12112_19_gram632_run0.bind (run row12112Orientation.signs 3 0x21b7b1a4b263)) = box12112_19_gram632_run32 := by decide +kernel

private theorem box12112_19_gram632_run : box12112_19_gram631_left.bind (run row12112Orientation.signs 35 0x21b7b1a4b263b453b372a152a2b14321421054bab1a5b563b263b372b172b4324391403172859183b263b37293624391927175217285a194728391837183b263b37281528132) = box12112_19_gram632_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x21b7b1a4b263b453b372a152a2b14321421054bab1a5b563b263b372b172b4324391403172859183b263b37293624391927175217285a194728391837183b263b37281528132 box12112_19_gram632_run0_eq (box12112_19_gram632_run32_eq)

def box12112_19_gram632 : Tree 12 := .close 35 0x21b7b1a4b263b453b372a152a2b14321421054bab1a5b563b263b372b172b4324391403172859183b263b37293624391927175217285a194728391837183b263b37281528132
private theorem box12112_19_gram632_checked : box12112_19_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram631_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram632_run (by decide +kernel)

private def box12112_19_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram631_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b37272857521718381528132))).map Grid.toRows)
private def box12112_19_gram633_run0 : Option (Grid 12) := box12112_19_gram633_run0Rows.map Grid.ofRows
private theorem box12112_19_gram633_run0_eq : (box12112_19_gram631_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b37272857521718381528132)) = box12112_19_gram633_run0 := by decide +kernel

private theorem box12112_19_gram633_run : box12112_19_gram631_right.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b37272857521718381528132) = box12112_19_gram633_run0 :=
  box12112_19_gram633_run0_eq

private def box12112_19_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram633_run0 0 0 2 3 (71038586474796) false).map Grid.toRows)
private def box12112_19_gram633_left : Option (Grid 12) := box12112_19_gram633_leftRows.map Grid.ofRows
private theorem box12112_19_gram633_left_eq : splitChild? row12112Orientation.signs box12112_19_gram633_run0 0 0 2 3 (71038586474796) false = box12112_19_gram633_left := by decide +kernel

private def box12112_19_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram633_run0 0 0 2 3 (71038586474796) true).map Grid.toRows)
private def box12112_19_gram633_right : Option (Grid 12) := box12112_19_gram633_rightRows.map Grid.ofRows
private theorem box12112_19_gram633_right_eq : splitChild? row12112Orientation.signs box12112_19_gram633_run0 0 0 2 3 (71038586474796) true = box12112_19_gram633_right := by decide +kernel

private def box12112_19_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram633_left.bind (run row12112Orientation.signs 22 0xb73272b1b271b321b1a5a194728391837183b563b2635382b372b172936281526532b1328132713251322130))).map Grid.toRows)
private def box12112_19_gram634_run0 : Option (Grid 12) := box12112_19_gram634_run0Rows.map Grid.ofRows
private theorem box12112_19_gram634_run0_eq : (box12112_19_gram633_left.bind (run row12112Orientation.signs 22 0xb73272b1b271b321b1a5a194728391837183b563b2635382b372b172936281526532b1328132713251322130)) = box12112_19_gram634_run0 := by decide +kernel

private theorem box12112_19_gram634_run : box12112_19_gram633_left.bind (run row12112Orientation.signs 22 0xb73272b1b271b321b1a5a194728391837183b563b2635382b372b172936281526532b1328132713251322130) = box12112_19_gram634_run0 :=
  box12112_19_gram634_run0_eq

def box12112_19_gram634 : Tree 12 := .close 22 0xb73272b1b271b321b1a5a194728391837183b563b2635382b372b172936281526532b1328132713251322130
private theorem box12112_19_gram634_checked : box12112_19_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram633_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram634_run (by decide +kernel)

private def box12112_19_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram633_right.bind (run row12112Orientation.signs 32 0xb541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a5a194728391837183b563b2634253b372b172936281526532b13281326132513292712130))).map Grid.toRows)
private def box12112_19_gram635_run0 : Option (Grid 12) := box12112_19_gram635_run0Rows.map Grid.ofRows
private theorem box12112_19_gram635_run0_eq : (box12112_19_gram633_right.bind (run row12112Orientation.signs 32 0xb541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a5a194728391837183b563b2634253b372b172936281526532b13281326132513292712130)) = box12112_19_gram635_run0 := by decide +kernel

private def box12112_19_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram635_run0.bind (run row12112Orientation.signs 8 0xb541b521b42154ba51ba42a5b1a4a194))).map Grid.toRows)
private def box12112_19_gram635_run32 : Option (Grid 12) := box12112_19_gram635_run32Rows.map Grid.ofRows
private theorem box12112_19_gram635_run32_eq : (box12112_19_gram635_run0.bind (run row12112Orientation.signs 8 0xb541b521b42154ba51ba42a5b1a4a194)) = box12112_19_gram635_run32 := by decide +kernel

private theorem box12112_19_gram635_run : box12112_19_gram633_right.bind (run row12112Orientation.signs 40 0xb541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a5a194728391837183b563b2634253b372b172936281526532b13281326132513292712130) = box12112_19_gram635_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a5a194728391837183b563b2634253b372b172936281526532b13281326132513292712130 box12112_19_gram635_run0_eq (box12112_19_gram635_run32_eq)

def box12112_19_gram635 : Tree 12 := .close 40 0xb541b521b42154ba51ba42a5b1a4a194b563a982b372b172a152b432a2b1439192715461a251b3214210b1a5a194728391837183b563b2634253b372b172936281526532b13281326132513292712130
private theorem box12112_19_gram635_checked : box12112_19_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram633_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram635_run (by decide +kernel)

def box12112_19_gram633 : Tree 12 := .split 11 0xb263b372b263b372b263b37272857521718381528132 2 3 (71038586474796) box12112_19_gram634 box12112_19_gram635
private theorem box12112_19_gram633_checked : box12112_19_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram631_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram633_run box12112_19_gram633_left_eq box12112_19_gram633_right_eq box12112_19_gram634_checked box12112_19_gram635_checked

def box12112_19_gram631 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b263b37293629271b263916265326132 2 8 (-127148088925997) box12112_19_gram632 box12112_19_gram633
private theorem box12112_19_gram631_checked : box12112_19_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram630_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram631_run box12112_19_gram631_left_eq box12112_19_gram631_right_eq box12112_19_gram632_checked box12112_19_gram633_checked

private def box12112_19_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram630_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263916265326132))).map Grid.toRows)
private def box12112_19_gram636_run0 : Option (Grid 12) := box12112_19_gram636_run0Rows.map Grid.ofRows
private theorem box12112_19_gram636_run0_eq : (box12112_19_gram630_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263916265326132)) = box12112_19_gram636_run0 := by decide +kernel

private theorem box12112_19_gram636_run : box12112_19_gram630_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372b263b372b263916265326132) = box12112_19_gram636_run0 :=
  box12112_19_gram636_run0_eq

private def box12112_19_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram636_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram636_left : Option (Grid 12) := box12112_19_gram636_leftRows.map Grid.ofRows
private theorem box12112_19_gram636_left_eq : splitChild? row12112Orientation.signs box12112_19_gram636_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram636_left := by decide +kernel

private def box12112_19_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram636_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram636_right : Option (Grid 12) := box12112_19_gram636_rightRows.map Grid.ofRows
private theorem box12112_19_gram636_right_eq : splitChild? row12112Orientation.signs box12112_19_gram636_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram636_right := by decide +kernel

private def box12112_19_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram636_left.bind (run row12112Orientation.signs 31 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285a1949183b563b263b372b172936292717521728572837183b263b37281528132))).map Grid.toRows)
private def box12112_19_gram637_run0 : Option (Grid 12) := box12112_19_gram637_run0Rows.map Grid.ofRows
private theorem box12112_19_gram637_run0_eq : (box12112_19_gram636_left.bind (run row12112Orientation.signs 31 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285a1949183b563b263b372b172936292717521728572837183b263b37281528132)) = box12112_19_gram637_run0 := by decide +kernel

private theorem box12112_19_gram637_run : box12112_19_gram636_left.bind (run row12112Orientation.signs 31 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285a1949183b563b263b372b172936292717521728572837183b263b37281528132) = box12112_19_gram637_run0 :=
  box12112_19_gram637_run0_eq

def box12112_19_gram637 : Tree 12 := .close 31 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285a1949183b563b263b372b172936292717521728572837183b263b37281528132
private theorem box12112_19_gram637_checked : box12112_19_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram636_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram637_run (by decide +kernel)

private def box12112_19_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram636_right.bind (run row12112Orientation.signs 18 0xb263b372b263b3724031b263b37243917285b263b3729362927175217285718381528132))).map Grid.toRows)
private def box12112_19_gram638_run0 : Option (Grid 12) := box12112_19_gram638_run0Rows.map Grid.ofRows
private theorem box12112_19_gram638_run0_eq : (box12112_19_gram636_right.bind (run row12112Orientation.signs 18 0xb263b372b263b3724031b263b37243917285b263b3729362927175217285718381528132)) = box12112_19_gram638_run0 := by decide +kernel

private theorem box12112_19_gram638_run : box12112_19_gram636_right.bind (run row12112Orientation.signs 18 0xb263b372b263b3724031b263b37243917285b263b3729362927175217285718381528132) = box12112_19_gram638_run0 :=
  box12112_19_gram638_run0_eq

private def box12112_19_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram638_run0 0 0 2 3 (71038586474796) false).map Grid.toRows)
private def box12112_19_gram638_left : Option (Grid 12) := box12112_19_gram638_leftRows.map Grid.ofRows
private theorem box12112_19_gram638_left_eq : splitChild? row12112Orientation.signs box12112_19_gram638_run0 0 0 2 3 (71038586474796) false = box12112_19_gram638_left := by decide +kernel

private def box12112_19_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram638_run0 0 0 2 3 (71038586474796) true).map Grid.toRows)
private def box12112_19_gram638_right : Option (Grid 12) := box12112_19_gram638_rightRows.map Grid.ofRows
private theorem box12112_19_gram638_right_eq : splitChild? row12112Orientation.signs box12112_19_gram638_run0 0 0 2 3 (71038586474796) true = box12112_19_gram638_right := by decide +kernel

private def box12112_19_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram638_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635382b372916281526532613251322130))).map Grid.toRows)
private def box12112_19_gram639_run0 : Option (Grid 12) := box12112_19_gram639_run0Rows.map Grid.ofRows
private theorem box12112_19_gram639_run0_eq : (box12112_19_gram638_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635382b372916281526532613251322130)) = box12112_19_gram639_run0 := by decide +kernel

private theorem box12112_19_gram639_run : box12112_19_gram638_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2635382b372916281526532613251322130) = box12112_19_gram639_run0 :=
  box12112_19_gram639_run0_eq

def box12112_19_gram639 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b2635382b372916281526532613251322130
private theorem box12112_19_gram639_checked : box12112_19_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram638_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram639_run (by decide +kernel)

private def box12112_19_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram638_right.bind (run row12112Orientation.signs 32 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a57285a194978372837183b563b2634253b3729362916281526532b132813261325132927175212130))).map Grid.toRows)
private def box12112_19_gram640_run0 : Option (Grid 12) := box12112_19_gram640_run0Rows.map Grid.ofRows
private theorem box12112_19_gram640_run0_eq : (box12112_19_gram638_right.bind (run row12112Orientation.signs 32 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a57285a194978372837183b563b2634253b3729362916281526532b132813261325132927175212130)) = box12112_19_gram640_run0 := by decide +kernel

private def box12112_19_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram640_run0.bind (run row12112Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12112_19_gram640_run32 : Option (Grid 12) := box12112_19_gram640_run32Rows.map Grid.ofRows
private theorem box12112_19_gram640_run32_eq : (box12112_19_gram640_run0.bind (run row12112Orientation.signs 1 0xb1a4)) = box12112_19_gram640_run32 := by decide +kernel

private theorem box12112_19_gram640_run : box12112_19_gram638_right.bind (run row12112Orientation.signs 33 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a57285a194978372837183b563b2634253b3729362916281526532b132813261325132927175212130) = box12112_19_gram640_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a57285a194978372837183b563b2634253b3729362916281526532b132813261325132927175212130 box12112_19_gram640_run0_eq (box12112_19_gram640_run32_eq)

def box12112_19_gram640 : Tree 12 := .close 33 0xb1a4a194a982b172a152b432a2b143919271a251b3214210b1a57285a194978372837183b563b2634253b3729362916281526532b132813261325132927175212130
private theorem box12112_19_gram640_checked : box12112_19_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram638_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram640_run (by decide +kernel)

def box12112_19_gram638 : Tree 12 := .split 18 0xb263b372b263b3724031b263b37243917285b263b3729362927175217285718381528132 2 3 (71038586474796) box12112_19_gram639 box12112_19_gram640
private theorem box12112_19_gram638_checked : box12112_19_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram636_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram638_run box12112_19_gram638_left_eq box12112_19_gram638_right_eq box12112_19_gram639_checked box12112_19_gram640_checked

def box12112_19_gram636 : Tree 12 := .split 12 0xb263b372b263b372b263b372b263b372b263916265326132 2 8 (-127148088925997) box12112_19_gram637 box12112_19_gram638
private theorem box12112_19_gram636_checked : box12112_19_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram630_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram636_run box12112_19_gram636_left_eq box12112_19_gram636_right_eq box12112_19_gram637_checked box12112_19_gram638_checked

def box12112_19_gram630 : Tree 12 := .split 13 0x72857521728592717521728371834253b1628152813251322130 3 6 (52854312531021) box12112_19_gram631 box12112_19_gram636
private theorem box12112_19_gram630_checked : box12112_19_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram620_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram630_run box12112_19_gram630_left_eq box12112_19_gram630_right_eq box12112_19_gram631_checked box12112_19_gram636_checked

def box12112_19_gram620 : Tree 12 := .split 2 0x91727285 2 3 (64298977038506) box12112_19_gram621 box12112_19_gram630
private theorem box12112_19_gram620_checked : box12112_19_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram614_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram620_run box12112_19_gram620_left_eq box12112_19_gram620_right_eq box12112_19_gram621_checked box12112_19_gram630_checked

def box12112_19_gram614 : Tree 12 := .split 2 0x75637683 2 8 (-138624396537689) box12112_19_gram615 box12112_19_gram620
theorem box12112_19_gram614_checked : box12112_19_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram590_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram614_run box12112_19_gram614_left_eq box12112_19_gram614_right_eq box12112_19_gram615_checked box12112_19_gram620_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
