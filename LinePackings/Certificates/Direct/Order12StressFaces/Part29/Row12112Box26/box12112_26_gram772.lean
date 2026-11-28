module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram738_right.bind (run row12112Orientation.signs 3 0x516265326132))).map Grid.toRows)
private def box12112_26_gram772_run0 : Option (Grid 12) := box12112_26_gram772_run0Rows.map Grid.ofRows
private theorem box12112_26_gram772_run0_eq : (box12112_26_gram738_right.bind (run row12112Orientation.signs 3 0x516265326132)) = box12112_26_gram772_run0 := by decide +kernel

private theorem box12112_26_gram772_run : box12112_26_gram738_right.bind (run row12112Orientation.signs 3 0x516265326132) = box12112_26_gram772_run0 :=
  box12112_26_gram772_run0_eq

private def box12112_26_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram772_run0 0 0 2 8 (-140865401964690) false).map Grid.toRows)
private def box12112_26_gram772_left : Option (Grid 12) := box12112_26_gram772_leftRows.map Grid.ofRows
private theorem box12112_26_gram772_left_eq : splitChild? row12112Orientation.signs box12112_26_gram772_run0 0 0 2 8 (-140865401964690) false = box12112_26_gram772_left := by decide +kernel

private def box12112_26_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram772_run0 0 0 2 8 (-140865401964690) true).map Grid.toRows)
private def box12112_26_gram772_right : Option (Grid 12) := box12112_26_gram772_rightRows.map Grid.ofRows
private theorem box12112_26_gram772_right_eq : splitChild? row12112Orientation.signs box12112_26_gram772_run0 0 0 2 8 (-140865401964690) true = box12112_26_gram772_right := by decide +kernel

private def box12112_26_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram772_left.bind (run row12112Orientation.signs 1 0xb162))).map Grid.toRows)
private def box12112_26_gram773_run0 : Option (Grid 12) := box12112_26_gram773_run0Rows.map Grid.ofRows
private theorem box12112_26_gram773_run0_eq : (box12112_26_gram772_left.bind (run row12112Orientation.signs 1 0xb162)) = box12112_26_gram773_run0 := by decide +kernel

private theorem box12112_26_gram773_run : box12112_26_gram772_left.bind (run row12112Orientation.signs 1 0xb162) = box12112_26_gram773_run0 :=
  box12112_26_gram773_run0_eq

private def box12112_26_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram773_run0 0 0 2 3 (65247151483607) false).map Grid.toRows)
private def box12112_26_gram773_left : Option (Grid 12) := box12112_26_gram773_leftRows.map Grid.ofRows
private theorem box12112_26_gram773_left_eq : splitChild? row12112Orientation.signs box12112_26_gram773_run0 0 0 2 3 (65247151483607) false = box12112_26_gram773_left := by decide +kernel

private def box12112_26_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram773_run0 0 0 2 3 (65247151483607) true).map Grid.toRows)
private def box12112_26_gram773_right : Option (Grid 12) := box12112_26_gram773_rightRows.map Grid.ofRows
private theorem box12112_26_gram773_right_eq : splitChild? row12112Orientation.signs box12112_26_gram773_run0 0 0 2 3 (65247151483607) true = box12112_26_gram773_right := by decide +kernel

private def box12112_26_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram773_left.bind (run row12112Orientation.signs 9 0x728592717521728371838152813251322130))).map Grid.toRows)
private def box12112_26_gram774_run0 : Option (Grid 12) := box12112_26_gram774_run0Rows.map Grid.ofRows
private theorem box12112_26_gram774_run0_eq : (box12112_26_gram773_left.bind (run row12112Orientation.signs 9 0x728592717521728371838152813251322130)) = box12112_26_gram774_run0 := by decide +kernel

private theorem box12112_26_gram774_run : box12112_26_gram773_left.bind (run row12112Orientation.signs 9 0x728592717521728371838152813251322130) = box12112_26_gram774_run0 :=
  box12112_26_gram774_run0_eq

private def box12112_26_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram774_run0 0 0 3 6 (55482367131839) false).map Grid.toRows)
private def box12112_26_gram774_left : Option (Grid 12) := box12112_26_gram774_leftRows.map Grid.ofRows
private theorem box12112_26_gram774_left_eq : splitChild? row12112Orientation.signs box12112_26_gram774_run0 0 0 3 6 (55482367131839) false = box12112_26_gram774_left := by decide +kernel

private def box12112_26_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram774_run0 0 0 3 6 (55482367131839) true).map Grid.toRows)
private def box12112_26_gram774_right : Option (Grid 12) := box12112_26_gram774_rightRows.map Grid.ofRows
private theorem box12112_26_gram774_right_eq : splitChild? row12112Orientation.signs box12112_26_gram774_run0 0 0 3 6 (55482367131839) true = box12112_26_gram774_right := by decide +kernel

private def box12112_26_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram774_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b3724210b263b3724031b263b37243919183b263b37293629271a1949183b263936265326132))).map Grid.toRows)
private def box12112_26_gram775_run0 : Option (Grid 12) := box12112_26_gram775_run0Rows.map Grid.ofRows
private theorem box12112_26_gram775_run0_eq : (box12112_26_gram774_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b3724210b263b3724031b263b37243919183b263b37293629271a1949183b263936265326132)) = box12112_26_gram775_run0 := by decide +kernel

private theorem box12112_26_gram775_run : box12112_26_gram774_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b3724210b263b3724031b263b37243919183b263b37293629271a1949183b263936265326132) = box12112_26_gram775_run0 :=
  box12112_26_gram775_run0_eq

private def box12112_26_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram775_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram775_left : Option (Grid 12) := box12112_26_gram775_leftRows.map Grid.ofRows
private theorem box12112_26_gram775_left_eq : splitChild? row12112Orientation.signs box12112_26_gram775_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram775_left := by decide +kernel

private def box12112_26_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram775_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram775_right : Option (Grid 12) := box12112_26_gram775_rightRows.map Grid.ofRows
private theorem box12112_26_gram775_right_eq : splitChild? row12112Orientation.signs box12112_26_gram775_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram775_right := by decide +kernel

private def box12112_26_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram775_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram776_run0 : Option (Grid 12) := box12112_26_gram776_run0Rows.map Grid.ofRows
private theorem box12112_26_gram776_run0_eq : (box12112_26_gram775_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram776_run0 := by decide +kernel

private theorem box12112_26_gram776_run : box12112_26_gram775_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram776_run0 :=
  box12112_26_gram776_run0_eq

def box12112_26_gram776 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram776_checked : box12112_26_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram775_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram776_run (by decide +kernel)

private def box12112_26_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram775_right.bind (run row12112Orientation.signs 32 0x54b15461b451b52154ba51bab1a4b563b372a152b432b132a2b143914251b32154bab1a59183b563b263b372b1729362b432b132713251324391927172859183718342535382b3728132))).map Grid.toRows)
private def box12112_26_gram777_run0 : Option (Grid 12) := box12112_26_gram777_run0Rows.map Grid.ofRows
private theorem box12112_26_gram777_run0_eq : (box12112_26_gram775_right.bind (run row12112Orientation.signs 32 0x54b15461b451b52154ba51bab1a4b563b372a152b432b132a2b143914251b32154bab1a59183b563b263b372b1729362b432b132713251324391927172859183718342535382b3728132)) = box12112_26_gram777_run0 := by decide +kernel

private def box12112_26_gram777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram777_run0.bind (run row12112Orientation.signs 5 0x54b15461b451b52154ba))).map Grid.toRows)
private def box12112_26_gram777_run32 : Option (Grid 12) := box12112_26_gram777_run32Rows.map Grid.ofRows
private theorem box12112_26_gram777_run32_eq : (box12112_26_gram777_run0.bind (run row12112Orientation.signs 5 0x54b15461b451b52154ba)) = box12112_26_gram777_run32 := by decide +kernel

private theorem box12112_26_gram777_run : box12112_26_gram775_right.bind (run row12112Orientation.signs 37 0x54b15461b451b52154ba51bab1a4b563b372a152b432b132a2b143914251b32154bab1a59183b563b263b372b1729362b432b132713251324391927172859183718342535382b3728132) = box12112_26_gram777_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x54b15461b451b52154ba51bab1a4b563b372a152b432b132a2b143914251b32154bab1a59183b563b263b372b1729362b432b132713251324391927172859183718342535382b3728132 box12112_26_gram777_run0_eq (box12112_26_gram777_run32_eq)

def box12112_26_gram777 : Tree 12 := .close 37 0x54b15461b451b52154ba51bab1a4b563b372a152b432b132a2b143914251b32154bab1a59183b563b263b372b1729362b432b132713251324391927172859183718342535382b3728132
private theorem box12112_26_gram777_checked : box12112_26_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram775_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram777_run (by decide +kernel)

def box12112_26_gram775 : Tree 12 := .split 24 0xb263b372b263b372b263b3724210b263b3724031b263b37243919183b263b37293629271a1949183b263936265326132 2 8 (-152183712950926) box12112_26_gram776 box12112_26_gram777
private theorem box12112_26_gram775_checked : box12112_26_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram774_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram775_run box12112_26_gram775_left_eq box12112_26_gram775_right_eq box12112_26_gram776_checked box12112_26_gram777_checked

private theorem box12112_26_gram778_run : box12112_26_gram774_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram774_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram774_right

private def box12112_26_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram774_right 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram778_left : Option (Grid 12) := box12112_26_gram778_leftRows.map Grid.ofRows
private theorem box12112_26_gram778_left_eq : splitChild? row12112Orientation.signs box12112_26_gram774_right 0 0 2 8 (-152183712950926) false = box12112_26_gram778_left := by decide +kernel

private def box12112_26_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram774_right 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram778_right : Option (Grid 12) := box12112_26_gram778_rightRows.map Grid.ofRows
private theorem box12112_26_gram778_right_eq : splitChild? row12112Orientation.signs box12112_26_gram774_right 0 0 2 8 (-152183712950926) true = box12112_26_gram778_right := by decide +kernel

private def box12112_26_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram778_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram779_run0 : Option (Grid 12) := box12112_26_gram779_run0Rows.map Grid.ofRows
private theorem box12112_26_gram779_run0_eq : (box12112_26_gram778_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram779_run0 := by decide +kernel

private theorem box12112_26_gram779_run : box12112_26_gram778_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram779_run0 :=
  box12112_26_gram779_run0_eq

def box12112_26_gram779 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram779_checked : box12112_26_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram778_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram779_run (by decide +kernel)

private def box12112_26_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram778_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727285b2635382))).map Grid.toRows)
private def box12112_26_gram780_run0 : Option (Grid 12) := box12112_26_gram780_run0Rows.map Grid.ofRows
private theorem box12112_26_gram780_run0_eq : (box12112_26_gram778_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727285b2635382)) = box12112_26_gram780_run0 := by decide +kernel

private theorem box12112_26_gram780_run : box12112_26_gram778_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b3727285b2635382) = box12112_26_gram780_run0 :=
  box12112_26_gram780_run0_eq

private def box12112_26_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram780_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram780_left : Option (Grid 12) := box12112_26_gram780_leftRows.map Grid.ofRows
private theorem box12112_26_gram780_left_eq : splitChild? row12112Orientation.signs box12112_26_gram780_run0 0 0 2 3 (58986341586727) false = box12112_26_gram780_left := by decide +kernel

private def box12112_26_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram780_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram780_right : Option (Grid 12) := box12112_26_gram780_rightRows.map Grid.ofRows
private theorem box12112_26_gram780_right_eq : splitChild? row12112Orientation.signs box12112_26_gram780_run0 0 0 2 3 (58986341586727) true = box12112_26_gram780_right := by decide +kernel

private def box12112_26_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram780_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1949183b563b2635382b372b1729362653281327132513292712130))).map Grid.toRows)
private def box12112_26_gram781_run0 : Option (Grid 12) := box12112_26_gram781_run0Rows.map Grid.ofRows
private theorem box12112_26_gram781_run0_eq : (box12112_26_gram780_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1949183b563b2635382b372b1729362653281327132513292712130)) = box12112_26_gram781_run0 := by decide +kernel

private theorem box12112_26_gram781_run : box12112_26_gram780_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a1949183b563b2635382b372b1729362653281327132513292712130) = box12112_26_gram781_run0 :=
  box12112_26_gram781_run0_eq

def box12112_26_gram781 : Tree 12 := .close 16 0x21b7b1a5a1949183b563b2635382b372b1729362653281327132513292712130
private theorem box12112_26_gram781_checked : box12112_26_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram780_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram781_run (by decide +kernel)

private def box12112_26_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram780_right.bind (run row12112Orientation.signs 14 0xb1a5a19491835183b563b3825382b37293626532b132813251322130))).map Grid.toRows)
private def box12112_26_gram782_run0 : Option (Grid 12) := box12112_26_gram782_run0Rows.map Grid.ofRows
private theorem box12112_26_gram782_run0_eq : (box12112_26_gram780_right.bind (run row12112Orientation.signs 14 0xb1a5a19491835183b563b3825382b37293626532b132813251322130)) = box12112_26_gram782_run0 := by decide +kernel

private theorem box12112_26_gram782_run : box12112_26_gram780_right.bind (run row12112Orientation.signs 14 0xb1a5a19491835183b563b3825382b37293626532b132813251322130) = box12112_26_gram782_run0 :=
  box12112_26_gram782_run0_eq

def box12112_26_gram782 : Tree 12 := .close 14 0xb1a5a19491835183b563b3825382b37293626532b132813251322130
private theorem box12112_26_gram782_checked : box12112_26_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram780_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram782_run (by decide +kernel)

def box12112_26_gram780 : Tree 12 := .split 9 0xb263b372b263b372b263b3727285b2635382 2 3 (58986341586727) box12112_26_gram781 box12112_26_gram782
private theorem box12112_26_gram780_checked : box12112_26_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram778_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram780_run box12112_26_gram780_left_eq box12112_26_gram780_right_eq box12112_26_gram781_checked box12112_26_gram782_checked

def box12112_26_gram778 : Tree 12 := .split 0 0x0 2 8 (-152183712950926) box12112_26_gram779 box12112_26_gram780
private theorem box12112_26_gram778_checked : box12112_26_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram774_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram778_run box12112_26_gram778_left_eq box12112_26_gram778_right_eq box12112_26_gram779_checked box12112_26_gram780_checked

def box12112_26_gram774 : Tree 12 := .split 9 0x728592717521728371838152813251322130 3 6 (55482367131839) box12112_26_gram775 box12112_26_gram778
private theorem box12112_26_gram774_checked : box12112_26_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram773_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram774_run box12112_26_gram774_left_eq box12112_26_gram774_right_eq box12112_26_gram775_checked box12112_26_gram778_checked

private def box12112_26_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram773_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_26_gram783_run0 : Option (Grid 12) := box12112_26_gram783_run0Rows.map Grid.ofRows
private theorem box12112_26_gram783_run0_eq : (box12112_26_gram773_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_26_gram783_run0 := by decide +kernel

private theorem box12112_26_gram783_run : box12112_26_gram773_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_26_gram783_run0 :=
  box12112_26_gram783_run0_eq

def box12112_26_gram783 : Tree 12 := .close 1 0x8032
private theorem box12112_26_gram783_checked : box12112_26_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram773_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram783_run (by decide +kernel)

def box12112_26_gram773 : Tree 12 := .split 1 0xb162 2 3 (65247151483607) box12112_26_gram774 box12112_26_gram783
private theorem box12112_26_gram773_checked : box12112_26_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram772_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram773_run box12112_26_gram773_left_eq box12112_26_gram773_right_eq box12112_26_gram774_checked box12112_26_gram783_checked

private theorem box12112_26_gram784_run : box12112_26_gram772_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram772_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram772_right

private def box12112_26_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram772_right 0 0 2 3 (65247151483607) false).map Grid.toRows)
private def box12112_26_gram784_left : Option (Grid 12) := box12112_26_gram784_leftRows.map Grid.ofRows
private theorem box12112_26_gram784_left_eq : splitChild? row12112Orientation.signs box12112_26_gram772_right 0 0 2 3 (65247151483607) false = box12112_26_gram784_left := by decide +kernel

private def box12112_26_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram772_right 0 0 2 3 (65247151483607) true).map Grid.toRows)
private def box12112_26_gram784_right : Option (Grid 12) := box12112_26_gram784_rightRows.map Grid.ofRows
private theorem box12112_26_gram784_right_eq : splitChild? row12112Orientation.signs box12112_26_gram772_right 0 0 2 3 (65247151483607) true = box12112_26_gram784_right := by decide +kernel

private def box12112_26_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram784_left.bind (run row12112Orientation.signs 9 0x927172857521728575217283b16251322130))).map Grid.toRows)
private def box12112_26_gram785_run0 : Option (Grid 12) := box12112_26_gram785_run0Rows.map Grid.ofRows
private theorem box12112_26_gram785_run0_eq : (box12112_26_gram784_left.bind (run row12112Orientation.signs 9 0x927172857521728575217283b16251322130)) = box12112_26_gram785_run0 := by decide +kernel

private theorem box12112_26_gram785_run : box12112_26_gram784_left.bind (run row12112Orientation.signs 9 0x927172857521728575217283b16251322130) = box12112_26_gram785_run0 :=
  box12112_26_gram785_run0_eq

private def box12112_26_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram785_run0 0 0 3 6 (55482367131839) false).map Grid.toRows)
private def box12112_26_gram785_left : Option (Grid 12) := box12112_26_gram785_leftRows.map Grid.ofRows
private theorem box12112_26_gram785_left_eq : splitChild? row12112Orientation.signs box12112_26_gram785_run0 0 0 3 6 (55482367131839) false = box12112_26_gram785_left := by decide +kernel

private def box12112_26_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram785_run0 0 0 3 6 (55482367131839) true).map Grid.toRows)
private def box12112_26_gram785_right : Option (Grid 12) := box12112_26_gram785_rightRows.map Grid.ofRows
private theorem box12112_26_gram785_right_eq : splitChild? row12112Orientation.signs box12112_26_gram785_run0 0 0 3 6 (55482367131839) true = box12112_26_gram785_right := by decide +kernel

private def box12112_26_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram785_left.bind (run row12112Orientation.signs 10 0xb263b37272857563b26376838163653261326032))).map Grid.toRows)
private def box12112_26_gram786_run0 : Option (Grid 12) := box12112_26_gram786_run0Rows.map Grid.ofRows
private theorem box12112_26_gram786_run0_eq : (box12112_26_gram785_left.bind (run row12112Orientation.signs 10 0xb263b37272857563b26376838163653261326032)) = box12112_26_gram786_run0 := by decide +kernel

private theorem box12112_26_gram786_run : box12112_26_gram785_left.bind (run row12112Orientation.signs 10 0xb263b37272857563b26376838163653261326032) = box12112_26_gram786_run0 :=
  box12112_26_gram786_run0_eq

private def box12112_26_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram786_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram786_left : Option (Grid 12) := box12112_26_gram786_leftRows.map Grid.ofRows
private theorem box12112_26_gram786_left_eq : splitChild? row12112Orientation.signs box12112_26_gram786_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram786_left := by decide +kernel

private def box12112_26_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram786_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram786_right : Option (Grid 12) := box12112_26_gram786_rightRows.map Grid.ofRows
private theorem box12112_26_gram786_right_eq : splitChild? row12112Orientation.signs box12112_26_gram786_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram786_right := by decide +kernel

private def box12112_26_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram786_left.bind (run row12112Orientation.signs 15 0x7285b263b37275217285b263b372713275217285b263b372713275217283))).map Grid.toRows)
private def box12112_26_gram787_run0 : Option (Grid 12) := box12112_26_gram787_run0Rows.map Grid.ofRows
private theorem box12112_26_gram787_run0_eq : (box12112_26_gram786_left.bind (run row12112Orientation.signs 15 0x7285b263b37275217285b263b372713275217285b263b372713275217283)) = box12112_26_gram787_run0 := by decide +kernel

private theorem box12112_26_gram787_run : box12112_26_gram786_left.bind (run row12112Orientation.signs 15 0x7285b263b37275217285b263b372713275217285b263b372713275217283) = box12112_26_gram787_run0 :=
  box12112_26_gram787_run0_eq

private def box12112_26_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram787_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram787_left : Option (Grid 12) := box12112_26_gram787_leftRows.map Grid.ofRows
private theorem box12112_26_gram787_left_eq : splitChild? row12112Orientation.signs box12112_26_gram787_run0 0 0 2 3 (58986341586727) false = box12112_26_gram787_left := by decide +kernel

private def box12112_26_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram787_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram787_right : Option (Grid 12) := box12112_26_gram787_rightRows.map Grid.ofRows
private theorem box12112_26_gram787_right_eq : splitChild? row12112Orientation.signs box12112_26_gram787_run0 0 0 2 3 (58986341586727) true = box12112_26_gram787_right := by decide +kernel

private def box12112_26_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram787_left.bind (run row12112Orientation.signs 21 0xb1a551a4b563b372a152b132a2b15461b321b1a5a194b563b263b37291626532b1326132513292712130))).map Grid.toRows)
private def box12112_26_gram788_run0 : Option (Grid 12) := box12112_26_gram788_run0Rows.map Grid.ofRows
private theorem box12112_26_gram788_run0_eq : (box12112_26_gram787_left.bind (run row12112Orientation.signs 21 0xb1a551a4b563b372a152b132a2b15461b321b1a5a194b563b263b37291626532b1326132513292712130)) = box12112_26_gram788_run0 := by decide +kernel

private theorem box12112_26_gram788_run : box12112_26_gram787_left.bind (run row12112Orientation.signs 21 0xb1a551a4b563b372a152b132a2b15461b321b1a5a194b563b263b37291626532b1326132513292712130) = box12112_26_gram788_run0 :=
  box12112_26_gram788_run0_eq

def box12112_26_gram788 : Tree 12 := .close 21 0xb1a551a4b563b372a152b132a2b15461b321b1a5a194b563b263b37291626532b1326132513292712130
private theorem box12112_26_gram788_checked : box12112_26_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram787_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram788_run (by decide +kernel)

private def box12112_26_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram787_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b132813251322130))).map Grid.toRows)
private def box12112_26_gram789_run0 : Option (Grid 12) := box12112_26_gram789_run0Rows.map Grid.ofRows
private theorem box12112_26_gram789_run0_eq : (box12112_26_gram787_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b132813251322130)) = box12112_26_gram789_run0 := by decide +kernel

private theorem box12112_26_gram789_run : box12112_26_gram787_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b132813251322130) = box12112_26_gram789_run0 :=
  box12112_26_gram789_run0_eq

def box12112_26_gram789 : Tree 12 := .close 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b132813251322130
private theorem box12112_26_gram789_checked : box12112_26_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram787_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram789_run (by decide +kernel)

def box12112_26_gram787 : Tree 12 := .split 15 0x7285b263b37275217285b263b372713275217285b263b372713275217283 2 3 (58986341586727) box12112_26_gram788 box12112_26_gram789
private theorem box12112_26_gram787_checked : box12112_26_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram786_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram787_run box12112_26_gram787_left_eq box12112_26_gram787_right_eq box12112_26_gram788_checked box12112_26_gram789_checked

private def box12112_26_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram786_right.bind (run row12112Orientation.signs 32 0x42b3426343214310421042966481645164804081403143b2b372425154969586b2638063b3728632813286738173b263b372763265327132513242857283b2635382b372))).map Grid.toRows)
private def box12112_26_gram790_run0 : Option (Grid 12) := box12112_26_gram790_run0Rows.map Grid.ofRows
private theorem box12112_26_gram790_run0_eq : (box12112_26_gram786_right.bind (run row12112Orientation.signs 32 0x42b3426343214310421042966481645164804081403143b2b372425154969586b2638063b3728632813286738173b263b372763265327132513242857283b2635382b372)) = box12112_26_gram790_run0 := by decide +kernel

private def box12112_26_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram790_run0.bind (run row12112Orientation.signs 2 0x42b34263))).map Grid.toRows)
private def box12112_26_gram790_run32 : Option (Grid 12) := box12112_26_gram790_run32Rows.map Grid.ofRows
private theorem box12112_26_gram790_run32_eq : (box12112_26_gram790_run0.bind (run row12112Orientation.signs 2 0x42b34263)) = box12112_26_gram790_run32 := by decide +kernel

private theorem box12112_26_gram790_run : box12112_26_gram786_right.bind (run row12112Orientation.signs 34 0x42b3426343214310421042966481645164804081403143b2b372425154969586b2638063b3728632813286738173b263b372763265327132513242857283b2635382b372) = box12112_26_gram790_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x42b3426343214310421042966481645164804081403143b2b372425154969586b2638063b3728632813286738173b263b372763265327132513242857283b2635382b372 box12112_26_gram790_run0_eq (box12112_26_gram790_run32_eq)

def box12112_26_gram790 : Tree 12 := .close 34 0x42b3426343214310421042966481645164804081403143b2b372425154969586b2638063b3728632813286738173b263b372763265327132513242857283b2635382b372
private theorem box12112_26_gram790_checked : box12112_26_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram786_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram790_run (by decide +kernel)

def box12112_26_gram786 : Tree 12 := .split 10 0xb263b37272857563b26376838163653261326032 2 8 (-129547090978454) box12112_26_gram787 box12112_26_gram790
private theorem box12112_26_gram786_checked : box12112_26_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram785_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram786_run box12112_26_gram786_left_eq box12112_26_gram786_right_eq box12112_26_gram787_checked box12112_26_gram790_checked

private def box12112_26_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram785_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b37272857563b2637263a1947683916265326132))).map Grid.toRows)
private def box12112_26_gram791_run0 : Option (Grid 12) := box12112_26_gram791_run0Rows.map Grid.ofRows
private theorem box12112_26_gram791_run0_eq : (box12112_26_gram785_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b37272857563b2637263a1947683916265326132)) = box12112_26_gram791_run0 := by decide +kernel

private theorem box12112_26_gram791_run : box12112_26_gram785_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b37272857563b2637263a1947683916265326132) = box12112_26_gram791_run0 :=
  box12112_26_gram791_run0_eq

private def box12112_26_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram791_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram791_left : Option (Grid 12) := box12112_26_gram791_leftRows.map Grid.ofRows
private theorem box12112_26_gram791_left_eq : splitChild? row12112Orientation.signs box12112_26_gram791_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram791_left := by decide +kernel

private def box12112_26_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram791_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram791_right : Option (Grid 12) := box12112_26_gram791_rightRows.map Grid.ofRows
private theorem box12112_26_gram791_right_eq : splitChild? row12112Orientation.signs box12112_26_gram791_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram791_right := by decide +kernel

private def box12112_26_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram791_left.bind (run row12112Orientation.signs 16 0x7285b263b37275217285b263b372713275217285b263b3727521713272857283))).map Grid.toRows)
private def box12112_26_gram792_run0 : Option (Grid 12) := box12112_26_gram792_run0Rows.map Grid.ofRows
private theorem box12112_26_gram792_run0_eq : (box12112_26_gram791_left.bind (run row12112Orientation.signs 16 0x7285b263b37275217285b263b372713275217285b263b3727521713272857283)) = box12112_26_gram792_run0 := by decide +kernel

private theorem box12112_26_gram792_run : box12112_26_gram791_left.bind (run row12112Orientation.signs 16 0x7285b263b37275217285b263b372713275217285b263b3727521713272857283) = box12112_26_gram792_run0 :=
  box12112_26_gram792_run0_eq

private def box12112_26_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram792_run0 0 0 2 3 (58986341586727) false).map Grid.toRows)
private def box12112_26_gram792_left : Option (Grid 12) := box12112_26_gram792_leftRows.map Grid.ofRows
private theorem box12112_26_gram792_left_eq : splitChild? row12112Orientation.signs box12112_26_gram792_run0 0 0 2 3 (58986341586727) false = box12112_26_gram792_left := by decide +kernel

private def box12112_26_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram792_run0 0 0 2 3 (58986341586727) true).map Grid.toRows)
private def box12112_26_gram792_right : Option (Grid 12) := box12112_26_gram792_rightRows.map Grid.ofRows
private theorem box12112_26_gram792_right_eq : splitChild? row12112Orientation.signs box12112_26_gram792_run0 0 0 2 3 (58986341586727) true = box12112_26_gram792_right := by decide +kernel

private def box12112_26_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram792_left.bind (run row12112Orientation.signs 24 0xb0a2a052b032a2b1a2513251b051a0515031b321532151bab1a5a194b563b263b37291626532b1326132513292712130))).map Grid.toRows)
private def box12112_26_gram793_run0 : Option (Grid 12) := box12112_26_gram793_run0Rows.map Grid.ofRows
private theorem box12112_26_gram793_run0_eq : (box12112_26_gram792_left.bind (run row12112Orientation.signs 24 0xb0a2a052b032a2b1a2513251b051a0515031b321532151bab1a5a194b563b263b37291626532b1326132513292712130)) = box12112_26_gram793_run0 := by decide +kernel

private theorem box12112_26_gram793_run : box12112_26_gram792_left.bind (run row12112Orientation.signs 24 0xb0a2a052b032a2b1a2513251b051a0515031b321532151bab1a5a194b563b263b37291626532b1326132513292712130) = box12112_26_gram793_run0 :=
  box12112_26_gram793_run0_eq

def box12112_26_gram793 : Tree 12 := .close 24 0xb0a2a052b032a2b1a2513251b051a0515031b321532151bab1a5a194b563b263b37291626532b1326132513292712130
private theorem box12112_26_gram793_checked : box12112_26_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram792_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram793_run (by decide +kernel)

private def box12112_26_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram792_right.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5a194b5639162b132613251322130))).map Grid.toRows)
private def box12112_26_gram794_run0 : Option (Grid 12) := box12112_26_gram794_run0Rows.map Grid.ofRows
private theorem box12112_26_gram794_run0_eq : (box12112_26_gram792_right.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5a194b5639162b132613251322130)) = box12112_26_gram794_run0 := by decide +kernel

private theorem box12112_26_gram794_run : box12112_26_gram792_right.bind (run row12112Orientation.signs 13 0xb1a2a152a2b1a25151bab1a5a194b5639162b132613251322130) = box12112_26_gram794_run0 :=
  box12112_26_gram794_run0_eq

def box12112_26_gram794 : Tree 12 := .close 13 0xb1a2a152a2b1a25151bab1a5a194b5639162b132613251322130
private theorem box12112_26_gram794_checked : box12112_26_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram792_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram794_run (by decide +kernel)

def box12112_26_gram792 : Tree 12 := .split 16 0x7285b263b37275217285b263b372713275217285b263b3727521713272857283 2 3 (58986341586727) box12112_26_gram793 box12112_26_gram794
private theorem box12112_26_gram792_checked : box12112_26_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram791_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram792_run box12112_26_gram792_left_eq box12112_26_gram792_right_eq box12112_26_gram793_checked box12112_26_gram794_checked

private def box12112_26_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram791_right.bind (run row12112Orientation.signs 32 0x321021b7b1a4a1547183b4a25482a1528152513242b15461425151baa2b8549695865386a8b5b863b563b263b372a152b8328632b1328132a2b8a8b586738173b863b563b263b372b83276326532713251327283b2635382b372))).map Grid.toRows)
private def box12112_26_gram795_run0 : Option (Grid 12) := box12112_26_gram795_run0Rows.map Grid.ofRows
private theorem box12112_26_gram795_run0_eq : (box12112_26_gram791_right.bind (run row12112Orientation.signs 32 0x321021b7b1a4a1547183b4a25482a1528152513242b15461425151baa2b8549695865386a8b5b863b563b263b372a152b8328632b1328132a2b8a8b586738173b863b563b263b372b83276326532713251327283b2635382b372)) = box12112_26_gram795_run0 := by decide +kernel

private def box12112_26_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram795_run0.bind (run row12112Orientation.signs 13 0x321021b7b1a4a1547183b4a25482a1528152513242b154614251))).map Grid.toRows)
private def box12112_26_gram795_run32 : Option (Grid 12) := box12112_26_gram795_run32Rows.map Grid.ofRows
private theorem box12112_26_gram795_run32_eq : (box12112_26_gram795_run0.bind (run row12112Orientation.signs 13 0x321021b7b1a4a1547183b4a25482a1528152513242b154614251)) = box12112_26_gram795_run32 := by decide +kernel

private theorem box12112_26_gram795_run : box12112_26_gram791_right.bind (run row12112Orientation.signs 45 0x321021b7b1a4a1547183b4a25482a1528152513242b15461425151baa2b8549695865386a8b5b863b563b263b372a152b8328632b1328132a2b8a8b586738173b863b563b263b372b83276326532713251327283b2635382b372) = box12112_26_gram795_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x321021b7b1a4a1547183b4a25482a1528152513242b15461425151baa2b8549695865386a8b5b863b563b263b372a152b8328632b1328132a2b8a8b586738173b863b563b263b372b83276326532713251327283b2635382b372 box12112_26_gram795_run0_eq (box12112_26_gram795_run32_eq)

def box12112_26_gram795 : Tree 12 := .close 45 0x321021b7b1a4a1547183b4a25482a1528152513242b15461425151baa2b8549695865386a8b5b863b563b263b372a152b8328632b1328132a2b8a8b586738173b863b563b263b372b83276326532713251327283b2635382b372
private theorem box12112_26_gram795_checked : box12112_26_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram791_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram795_run (by decide +kernel)

def box12112_26_gram791 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b37272857563b2637263a1947683916265326132 2 8 (-129547090978454) box12112_26_gram792 box12112_26_gram795
private theorem box12112_26_gram791_checked : box12112_26_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram785_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram791_run box12112_26_gram791_left_eq box12112_26_gram791_right_eq box12112_26_gram792_checked box12112_26_gram795_checked

def box12112_26_gram785 : Tree 12 := .split 9 0x927172857521728575217283b16251322130 3 6 (55482367131839) box12112_26_gram786 box12112_26_gram791
private theorem box12112_26_gram785_checked : box12112_26_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram784_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram785_run box12112_26_gram785_left_eq box12112_26_gram785_right_eq box12112_26_gram786_checked box12112_26_gram791_checked

private def box12112_26_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram784_right.bind (run row12112Orientation.signs 10 0x9271752172857521421072834253b16251322130))).map Grid.toRows)
private def box12112_26_gram796_run0 : Option (Grid 12) := box12112_26_gram796_run0Rows.map Grid.ofRows
private theorem box12112_26_gram796_run0_eq : (box12112_26_gram784_right.bind (run row12112Orientation.signs 10 0x9271752172857521421072834253b16251322130)) = box12112_26_gram796_run0 := by decide +kernel

private theorem box12112_26_gram796_run : box12112_26_gram784_right.bind (run row12112Orientation.signs 10 0x9271752172857521421072834253b16251322130) = box12112_26_gram796_run0 :=
  box12112_26_gram796_run0_eq

private def box12112_26_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram796_run0 0 0 3 6 (55482367131839) false).map Grid.toRows)
private def box12112_26_gram796_left : Option (Grid 12) := box12112_26_gram796_leftRows.map Grid.ofRows
private theorem box12112_26_gram796_left_eq : splitChild? row12112Orientation.signs box12112_26_gram796_run0 0 0 3 6 (55482367131839) false = box12112_26_gram796_left := by decide +kernel

private def box12112_26_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram796_run0 0 0 3 6 (55482367131839) true).map Grid.toRows)
private def box12112_26_gram796_right : Option (Grid 12) := box12112_26_gram796_rightRows.map Grid.ofRows
private theorem box12112_26_gram796_right_eq : splitChild? row12112Orientation.signs box12112_26_gram796_run0 0 0 3 6 (55482367131839) true = box12112_26_gram796_right := by decide +kernel

private def box12112_26_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram796_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639362653261326032))).map Grid.toRows)
private def box12112_26_gram797_run0 : Option (Grid 12) := box12112_26_gram797_run0Rows.map Grid.ofRows
private theorem box12112_26_gram797_run0_eq : (box12112_26_gram796_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639362653261326032)) = box12112_26_gram797_run0 := by decide +kernel

private theorem box12112_26_gram797_run : box12112_26_gram796_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639362653261326032) = box12112_26_gram797_run0 :=
  box12112_26_gram797_run0_eq

private def box12112_26_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram797_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram797_left : Option (Grid 12) := box12112_26_gram797_leftRows.map Grid.ofRows
private theorem box12112_26_gram797_left_eq : splitChild? row12112Orientation.signs box12112_26_gram797_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram797_left := by decide +kernel

private def box12112_26_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram797_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram797_right : Option (Grid 12) := box12112_26_gram797_rightRows.map Grid.ofRows
private theorem box12112_26_gram797_right_eq : splitChild? row12112Orientation.signs box12112_26_gram797_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram797_right := by decide +kernel

private def box12112_26_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram797_left.bind (run row12112Orientation.signs 32 0xb241b4214263645142514321421054ba4296b563b372b172b4324031432164304210b263b372403143217285b263b37243917521728572839183b263b3728132))).map Grid.toRows)
private def box12112_26_gram798_run0 : Option (Grid 12) := box12112_26_gram798_run0Rows.map Grid.ofRows
private theorem box12112_26_gram798_run0_eq : (box12112_26_gram797_left.bind (run row12112Orientation.signs 32 0xb241b4214263645142514321421054ba4296b563b372b172b4324031432164304210b263b372403143217285b263b37243917521728572839183b263b3728132)) = box12112_26_gram798_run0 := by decide +kernel

private theorem box12112_26_gram798_run : box12112_26_gram797_left.bind (run row12112Orientation.signs 32 0xb241b4214263645142514321421054ba4296b563b372b172b4324031432164304210b263b372403143217285b263b37243917521728572839183b263b3728132) = box12112_26_gram798_run0 :=
  box12112_26_gram798_run0_eq

def box12112_26_gram798 : Tree 12 := .close 32 0xb241b4214263645142514321421054ba4296b563b372b172b4324031432164304210b263b372403143217285b263b37243917521728572839183b263b3728132
private theorem box12112_26_gram798_checked : box12112_26_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram797_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram798_run (by decide +kernel)

private def box12112_26_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram797_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372403172854391752172859183718381528132))).map Grid.toRows)
private def box12112_26_gram799_run0 : Option (Grid 12) := box12112_26_gram799_run0Rows.map Grid.ofRows
private theorem box12112_26_gram799_run0_eq : (box12112_26_gram797_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372403172854391752172859183718381528132)) = box12112_26_gram799_run0 := by decide +kernel

private theorem box12112_26_gram799_run : box12112_26_gram797_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372403172854391752172859183718381528132) = box12112_26_gram799_run0 :=
  box12112_26_gram799_run0_eq

private def box12112_26_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram799_run0 0 0 2 3 (71507961380487) false).map Grid.toRows)
private def box12112_26_gram799_left : Option (Grid 12) := box12112_26_gram799_leftRows.map Grid.ofRows
private theorem box12112_26_gram799_left_eq : splitChild? row12112Orientation.signs box12112_26_gram799_run0 0 0 2 3 (71507961380487) false = box12112_26_gram799_left := by decide +kernel

private def box12112_26_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram799_run0 0 0 2 3 (71507961380487) true).map Grid.toRows)
private def box12112_26_gram799_right : Option (Grid 12) := box12112_26_gram799_rightRows.map Grid.ofRows
private theorem box12112_26_gram799_right_eq : splitChild? row12112Orientation.signs box12112_26_gram799_run0 0 0 2 3 (71507961380487) true = box12112_26_gram799_right := by decide +kernel

private def box12112_26_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram799_left.bind (run row12112Orientation.signs 32 0x6541643054ba51bab1a4a1949183b563a982b3729362a152b432b132a2b192714031b3214321b1a59783b563b2634253b372b1729362439192715461a25142107285a194728391837183b263b372936281526532813261325132927175212130))).map Grid.toRows)
private def box12112_26_gram800_run0 : Option (Grid 12) := box12112_26_gram800_run0Rows.map Grid.ofRows
private theorem box12112_26_gram800_run0_eq : (box12112_26_gram799_left.bind (run row12112Orientation.signs 32 0x6541643054ba51bab1a4a1949183b563a982b3729362a152b432b132a2b192714031b3214321b1a59783b563b2634253b372b1729362439192715461a25142107285a194728391837183b263b372936281526532813261325132927175212130)) = box12112_26_gram800_run0 := by decide +kernel

private def box12112_26_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram800_run0.bind (run row12112Orientation.signs 16 0x6541643054ba51bab1a4a1949183b563a982b3729362a152b432b132a2b19271))).map Grid.toRows)
private def box12112_26_gram800_run32 : Option (Grid 12) := box12112_26_gram800_run32Rows.map Grid.ofRows
private theorem box12112_26_gram800_run32_eq : (box12112_26_gram800_run0.bind (run row12112Orientation.signs 16 0x6541643054ba51bab1a4a1949183b563a982b3729362a152b432b132a2b19271)) = box12112_26_gram800_run32 := by decide +kernel

private theorem box12112_26_gram800_run : box12112_26_gram799_left.bind (run row12112Orientation.signs 48 0x6541643054ba51bab1a4a1949183b563a982b3729362a152b432b132a2b192714031b3214321b1a59783b563b2634253b372b1729362439192715461a25142107285a194728391837183b263b372936281526532813261325132927175212130) = box12112_26_gram800_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x6541643054ba51bab1a4a1949183b563a982b3729362a152b432b132a2b192714031b3214321b1a59783b563b2634253b372b1729362439192715461a25142107285a194728391837183b263b372936281526532813261325132927175212130 box12112_26_gram800_run0_eq (box12112_26_gram800_run32_eq)

def box12112_26_gram800 : Tree 12 := .close 48 0x6541643054ba51bab1a4a1949183b563a982b3729362a152b432b132a2b192714031b3214321b1a59783b563b2634253b372b1729362439192715461a25142107285a194728391837183b263b372936281526532813261325132927175212130
private theorem box12112_26_gram800_checked : box12112_26_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram799_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram800_run (by decide +kernel)

private def box12112_26_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram799_right.bind (run row12112Orientation.signs 29 0xb241b4214296b172b4326451425154bab563b263b372b432439142107285728391837183b2634253936281526532813261325132927175212130))).map Grid.toRows)
private def box12112_26_gram801_run0 : Option (Grid 12) := box12112_26_gram801_run0Rows.map Grid.ofRows
private theorem box12112_26_gram801_run0_eq : (box12112_26_gram799_right.bind (run row12112Orientation.signs 29 0xb241b4214296b172b4326451425154bab563b263b372b432439142107285728391837183b2634253936281526532813261325132927175212130)) = box12112_26_gram801_run0 := by decide +kernel

private theorem box12112_26_gram801_run : box12112_26_gram799_right.bind (run row12112Orientation.signs 29 0xb241b4214296b172b4326451425154bab563b263b372b432439142107285728391837183b2634253936281526532813261325132927175212130) = box12112_26_gram801_run0 :=
  box12112_26_gram801_run0_eq

def box12112_26_gram801 : Tree 12 := .close 29 0xb241b4214296b172b4326451425154bab563b263b372b432439142107285728391837183b2634253936281526532813261325132927175212130
private theorem box12112_26_gram801_checked : box12112_26_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram799_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram801_run (by decide +kernel)

def box12112_26_gram799 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372403172854391752172859183718381528132 2 3 (71507961380487) box12112_26_gram800 box12112_26_gram801
private theorem box12112_26_gram799_checked : box12112_26_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram797_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram799_run box12112_26_gram799_left_eq box12112_26_gram799_right_eq box12112_26_gram800_checked box12112_26_gram801_checked

def box12112_26_gram797 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b2639362653261326032 2 8 (-129547090978454) box12112_26_gram798 box12112_26_gram799
private theorem box12112_26_gram797_checked : box12112_26_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram796_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram797_run box12112_26_gram797_left_eq box12112_26_gram797_right_eq box12112_26_gram798_checked box12112_26_gram799_checked

private def box12112_26_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram796_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37293629271b263916265326132))).map Grid.toRows)
private def box12112_26_gram802_run0 : Option (Grid 12) := box12112_26_gram802_run0Rows.map Grid.ofRows
private theorem box12112_26_gram802_run0_eq : (box12112_26_gram796_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37293629271b263916265326132)) = box12112_26_gram802_run0 := by decide +kernel

private theorem box12112_26_gram802_run : box12112_26_gram796_right.bind (run row12112Orientation.signs 10 0xb263b372b263b37293629271b263916265326132) = box12112_26_gram802_run0 :=
  box12112_26_gram802_run0_eq

private def box12112_26_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram802_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram802_left : Option (Grid 12) := box12112_26_gram802_leftRows.map Grid.ofRows
private theorem box12112_26_gram802_left_eq : splitChild? row12112Orientation.signs box12112_26_gram802_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram802_left := by decide +kernel

private def box12112_26_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram802_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram802_right : Option (Grid 12) := box12112_26_gram802_rightRows.map Grid.ofRows
private theorem box12112_26_gram802_right_eq : splitChild? row12112Orientation.signs box12112_26_gram802_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram802_right := by decide +kernel

private def box12112_26_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram802_left.bind (run row12112Orientation.signs 32 0xb241b4214296b172b4326451425154bab563b263b372b43243214210b263b3724391403172859183b263b37293624391927175217285728391837183b263b37281528132))).map Grid.toRows)
private def box12112_26_gram803_run0 : Option (Grid 12) := box12112_26_gram803_run0Rows.map Grid.ofRows
private theorem box12112_26_gram803_run0_eq : (box12112_26_gram802_left.bind (run row12112Orientation.signs 32 0xb241b4214296b172b4326451425154bab563b263b372b43243214210b263b3724391403172859183b263b37293624391927175217285728391837183b263b37281528132)) = box12112_26_gram803_run0 := by decide +kernel

private def box12112_26_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram803_run0.bind (run row12112Orientation.signs 2 0xb241b421))).map Grid.toRows)
private def box12112_26_gram803_run32 : Option (Grid 12) := box12112_26_gram803_run32Rows.map Grid.ofRows
private theorem box12112_26_gram803_run32_eq : (box12112_26_gram803_run0.bind (run row12112Orientation.signs 2 0xb241b421)) = box12112_26_gram803_run32 := by decide +kernel

private theorem box12112_26_gram803_run : box12112_26_gram802_left.bind (run row12112Orientation.signs 34 0xb241b4214296b172b4326451425154bab563b263b372b43243214210b263b3724391403172859183b263b37293624391927175217285728391837183b263b37281528132) = box12112_26_gram803_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb241b4214296b172b4326451425154bab563b263b372b43243214210b263b3724391403172859183b263b37293624391927175217285728391837183b263b37281528132 box12112_26_gram803_run0_eq (box12112_26_gram803_run32_eq)

def box12112_26_gram803 : Tree 12 := .close 34 0xb241b4214296b172b4326451425154bab563b263b372b43243214210b263b3724391403172859183b263b37293624391927175217285728391837183b263b37281528132
private theorem box12112_26_gram803_checked : box12112_26_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram802_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram803_run (by decide +kernel)

private def box12112_26_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram802_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3724031b263b37243917285b263b37275217285718381528132))).map Grid.toRows)
private def box12112_26_gram804_run0 : Option (Grid 12) := box12112_26_gram804_run0Rows.map Grid.ofRows
private theorem box12112_26_gram804_run0_eq : (box12112_26_gram802_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3724031b263b37243917285b263b37275217285718381528132)) = box12112_26_gram804_run0 := by decide +kernel

private theorem box12112_26_gram804_run : box12112_26_gram802_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3724031b263b37243917285b263b37275217285718381528132) = box12112_26_gram804_run0 :=
  box12112_26_gram804_run0_eq

private def box12112_26_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram804_run0 0 0 2 3 (71507961380487) false).map Grid.toRows)
private def box12112_26_gram804_left : Option (Grid 12) := box12112_26_gram804_leftRows.map Grid.ofRows
private theorem box12112_26_gram804_left_eq : splitChild? row12112Orientation.signs box12112_26_gram804_run0 0 0 2 3 (71507961380487) false = box12112_26_gram804_left := by decide +kernel

private def box12112_26_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram804_run0 0 0 2 3 (71507961380487) true).map Grid.toRows)
private def box12112_26_gram804_right : Option (Grid 12) := box12112_26_gram804_rightRows.map Grid.ofRows
private theorem box12112_26_gram804_right_eq : splitChild? row12112Orientation.signs box12112_26_gram804_run0 0 0 2 3 (71507961380487) true = box12112_26_gram804_right := by decide +kernel

private def box12112_26_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram804_left.bind (run row12112Orientation.signs 32 0x217371b2b142b43242b14351425154ba51bab1a4a194b563b263a982b372b172a152b432a2b143915461a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532b1328132713261325132927175212130))).map Grid.toRows)
private def box12112_26_gram805_run0 : Option (Grid 12) := box12112_26_gram805_run0Rows.map Grid.ofRows
private theorem box12112_26_gram805_run0_eq : (box12112_26_gram804_left.bind (run row12112Orientation.signs 32 0x217371b2b142b43242b14351425154ba51bab1a4a194b563b263a982b372b172a152b432a2b143915461a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532b1328132713261325132927175212130)) = box12112_26_gram805_run0 := by decide +kernel

private def box12112_26_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram805_run0.bind (run row12112Orientation.signs 13 0x217371b2b142b43242b14351425154ba51bab1a4a194b563b263))).map Grid.toRows)
private def box12112_26_gram805_run32 : Option (Grid 12) := box12112_26_gram805_run32Rows.map Grid.ofRows
private theorem box12112_26_gram805_run32_eq : (box12112_26_gram805_run0.bind (run row12112Orientation.signs 13 0x217371b2b142b43242b14351425154ba51bab1a4a194b563b263)) = box12112_26_gram805_run32 := by decide +kernel

private theorem box12112_26_gram805_run : box12112_26_gram804_left.bind (run row12112Orientation.signs 45 0x217371b2b142b43242b14351425154ba51bab1a4a194b563b263a982b372b172a152b432a2b143915461a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532b1328132713261325132927175212130) = box12112_26_gram805_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x217371b2b142b43242b14351425154ba51bab1a4a194b563b263a982b372b172a152b432a2b143915461a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532b1328132713261325132927175212130 box12112_26_gram805_run0_eq (box12112_26_gram805_run32_eq)

def box12112_26_gram805 : Tree 12 := .close 45 0x217371b2b142b43242b14351425154ba51bab1a4a194b563b263a982b372b172a152b432a2b143915461a251b3214210b1a57285a19472837183b563b263b372b1729362916281526532b1328132713261325132927175212130
private theorem box12112_26_gram805_checked : box12112_26_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram804_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram805_run (by decide +kernel)

private def box12112_26_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram804_right.bind (run row12112Orientation.signs 32 0x42b3426343b2b372b342436164514251b4214321421054ba4296b563b263b372b172b432645142514031432154bab2634253b372b43243915461421072857283b563b2634253b37293629162653261325132927175212130))).map Grid.toRows)
private def box12112_26_gram806_run0 : Option (Grid 12) := box12112_26_gram806_run0Rows.map Grid.ofRows
private theorem box12112_26_gram806_run0_eq : (box12112_26_gram804_right.bind (run row12112Orientation.signs 32 0x42b3426343b2b372b342436164514251b4214321421054ba4296b563b263b372b172b432645142514031432154bab2634253b372b43243915461421072857283b563b2634253b37293629162653261325132927175212130)) = box12112_26_gram806_run0 := by decide +kernel

private def box12112_26_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram806_run0.bind (run row12112Orientation.signs 12 0x42b3426343b2b372b342436164514251b4214321421054ba))).map Grid.toRows)
private def box12112_26_gram806_run32 : Option (Grid 12) := box12112_26_gram806_run32Rows.map Grid.ofRows
private theorem box12112_26_gram806_run32_eq : (box12112_26_gram806_run0.bind (run row12112Orientation.signs 12 0x42b3426343b2b372b342436164514251b4214321421054ba)) = box12112_26_gram806_run32 := by decide +kernel

private theorem box12112_26_gram806_run : box12112_26_gram804_right.bind (run row12112Orientation.signs 44 0x42b3426343b2b372b342436164514251b4214321421054ba4296b563b263b372b172b432645142514031432154bab2634253b372b43243915461421072857283b563b2634253b37293629162653261325132927175212130) = box12112_26_gram806_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x42b3426343b2b372b342436164514251b4214321421054ba4296b563b263b372b172b432645142514031432154bab2634253b372b43243915461421072857283b563b2634253b37293629162653261325132927175212130 box12112_26_gram806_run0_eq (box12112_26_gram806_run32_eq)

def box12112_26_gram806 : Tree 12 := .close 44 0x42b3426343b2b372b342436164514251b4214321421054ba4296b563b263b372b172b432645142514031432154bab2634253b372b43243915461421072857283b563b2634253b37293629162653261325132927175212130
private theorem box12112_26_gram806_checked : box12112_26_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram804_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram806_run (by decide +kernel)

def box12112_26_gram804 : Tree 12 := .split 16 0xb263b372b263b3724031b263b37243917285b263b37275217285718381528132 2 3 (71507961380487) box12112_26_gram805 box12112_26_gram806
private theorem box12112_26_gram804_checked : box12112_26_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram802_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram804_run box12112_26_gram804_left_eq box12112_26_gram804_right_eq box12112_26_gram805_checked box12112_26_gram806_checked

def box12112_26_gram802 : Tree 12 := .split 10 0xb263b372b263b37293629271b263916265326132 2 8 (-129547090978454) box12112_26_gram803 box12112_26_gram804
private theorem box12112_26_gram802_checked : box12112_26_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram796_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram802_run box12112_26_gram802_left_eq box12112_26_gram802_right_eq box12112_26_gram803_checked box12112_26_gram804_checked

def box12112_26_gram796 : Tree 12 := .split 10 0x9271752172857521421072834253b16251322130 3 6 (55482367131839) box12112_26_gram797 box12112_26_gram802
private theorem box12112_26_gram796_checked : box12112_26_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram784_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram796_run box12112_26_gram796_left_eq box12112_26_gram796_right_eq box12112_26_gram797_checked box12112_26_gram802_checked

def box12112_26_gram784 : Tree 12 := .split 0 0x0 2 3 (65247151483607) box12112_26_gram785 box12112_26_gram796
private theorem box12112_26_gram784_checked : box12112_26_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram772_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram784_run box12112_26_gram784_left_eq box12112_26_gram784_right_eq box12112_26_gram785_checked box12112_26_gram796_checked

def box12112_26_gram772 : Tree 12 := .split 3 0x516265326132 2 8 (-140865401964690) box12112_26_gram773 box12112_26_gram784
theorem box12112_26_gram772_checked : box12112_26_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram738_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram772_run box12112_26_gram772_left_eq box12112_26_gram772_right_eq box12112_26_gram773_checked box12112_26_gram784_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
