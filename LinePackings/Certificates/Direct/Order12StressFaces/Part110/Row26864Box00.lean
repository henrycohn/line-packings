module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box26864_0_start : Option (Grid 12) := box26864_0_startRows.map Grid.ofRows
private theorem box26864_0_start_eq : (some (angleStart row26864Pattern row26864Cuts (203787883138514, 204157319045446))) = box26864_0_start := by decide +kernel

private def box26864_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_start.bind (run row26864Orientation.signs 10 0x823032102130321074a9a1849043804380412130))).map Grid.toRows)
private def box26864_0_gram0_run0 : Option (Grid 12) := box26864_0_gram0_run0Rows.map Grid.ofRows
private theorem box26864_0_gram0_run0_eq : (box26864_0_start.bind (run row26864Orientation.signs 10 0x823032102130321074a9a1849043804380412130)) = box26864_0_gram0_run0 := by decide +kernel

private theorem box26864_0_gram0_run : box26864_0_start.bind (run row26864Orientation.signs 10 0x823032102130321074a9a1849043804380412130) = box26864_0_gram0_run0 :=
  box26864_0_gram0_run0_eq

private def box26864_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram0_run0 0 0 1 7 (-34365175984282) false).map Grid.toRows)
private def box26864_0_gram0_left : Option (Grid 12) := box26864_0_gram0_leftRows.map Grid.ofRows
private theorem box26864_0_gram0_left_eq : splitChild? row26864Orientation.signs box26864_0_gram0_run0 0 0 1 7 (-34365175984282) false = box26864_0_gram0_left := by decide +kernel

private def box26864_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram0_run0 0 0 1 7 (-34365175984282) true).map Grid.toRows)
private def box26864_0_gram0_right : Option (Grid 12) := box26864_0_gram0_rightRows.map Grid.ofRows
private theorem box26864_0_gram0_right_eq : splitChild? row26864Orientation.signs box26864_0_gram0_run0 0 0 1 7 (-34365175984282) true = box26864_0_gram0_right := by decide +kernel

private def box26864_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram0_left.bind (run row26864Orientation.signs 2 0x87407081))).map Grid.toRows)
private def box26864_0_gram1_run0 : Option (Grid 12) := box26864_0_gram1_run0Rows.map Grid.ofRows
private theorem box26864_0_gram1_run0_eq : (box26864_0_gram0_left.bind (run row26864Orientation.signs 2 0x87407081)) = box26864_0_gram1_run0 := by decide +kernel

private theorem box26864_0_gram1_run : box26864_0_gram0_left.bind (run row26864Orientation.signs 2 0x87407081) = box26864_0_gram1_run0 :=
  box26864_0_gram1_run0_eq

private def box26864_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram1_run0 0 0 1 10 (105104335923112) false).map Grid.toRows)
private def box26864_0_gram1_left : Option (Grid 12) := box26864_0_gram1_leftRows.map Grid.ofRows
private theorem box26864_0_gram1_left_eq : splitChild? row26864Orientation.signs box26864_0_gram1_run0 0 0 1 10 (105104335923112) false = box26864_0_gram1_left := by decide +kernel

private def box26864_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram1_run0 0 0 1 10 (105104335923112) true).map Grid.toRows)
private def box26864_0_gram1_right : Option (Grid 12) := box26864_0_gram1_rightRows.map Grid.ofRows
private theorem box26864_0_gram1_right_eq : splitChild? row26864Orientation.signs box26864_0_gram1_run0 0 0 1 10 (105104335923112) true = box26864_0_gram1_right := by decide +kernel

private def box26864_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341))).map Grid.toRows)
private def box26864_0_gram2_run0 : Option (Grid 12) := box26864_0_gram2_run0Rows.map Grid.ofRows
private theorem box26864_0_gram2_run0_eq : (box26864_0_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341)) = box26864_0_gram2_run0 := by decide +kernel

private theorem box26864_0_gram2_run : box26864_0_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341) = box26864_0_gram2_run0 :=
  box26864_0_gram2_run0_eq

private def box26864_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram2_run0 0 0 1 7 (-106581072380075) false).map Grid.toRows)
private def box26864_0_gram2_left : Option (Grid 12) := box26864_0_gram2_leftRows.map Grid.ofRows
private theorem box26864_0_gram2_left_eq : splitChild? row26864Orientation.signs box26864_0_gram2_run0 0 0 1 7 (-106581072380075) false = box26864_0_gram2_left := by decide +kernel

private def box26864_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram2_run0 0 0 1 7 (-106581072380075) true).map Grid.toRows)
private def box26864_0_gram2_right : Option (Grid 12) := box26864_0_gram2_rightRows.map Grid.ofRows
private theorem box26864_0_gram2_right_eq : splitChild? row26864Orientation.signs box26864_0_gram2_run0 0 0 1 7 (-106581072380075) true = box26864_0_gram2_right := by decide +kernel

private def box26864_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram2_left.bind (run row26864Orientation.signs 9 0x872182303210718021808270874090727081))).map Grid.toRows)
private def box26864_0_gram3_run0 : Option (Grid 12) := box26864_0_gram3_run0Rows.map Grid.ofRows
private theorem box26864_0_gram3_run0_eq : (box26864_0_gram2_left.bind (run row26864Orientation.signs 9 0x872182303210718021808270874090727081)) = box26864_0_gram3_run0 := by decide +kernel

private theorem box26864_0_gram3_run : box26864_0_gram2_left.bind (run row26864Orientation.signs 9 0x872182303210718021808270874090727081) = box26864_0_gram3_run0 :=
  box26864_0_gram3_run0_eq

private def box26864_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram3_run0 0 0 1 10 (59357106998511) false).map Grid.toRows)
private def box26864_0_gram3_left : Option (Grid 12) := box26864_0_gram3_leftRows.map Grid.ofRows
private theorem box26864_0_gram3_left_eq : splitChild? row26864Orientation.signs box26864_0_gram3_run0 0 0 1 10 (59357106998511) false = box26864_0_gram3_left := by decide +kernel

private def box26864_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram3_run0 0 0 1 10 (59357106998511) true).map Grid.toRows)
private def box26864_0_gram3_right : Option (Grid 12) := box26864_0_gram3_rightRows.map Grid.ofRows
private theorem box26864_0_gram3_right_eq : splitChild? row26864Orientation.signs box26864_0_gram3_run0 0 0 1 10 (59357106998511) true = box26864_0_gram3_right := by decide +kernel

private def box26864_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram3_left.bind (run row26864Orientation.signs 8 0x74a07490a48070a890a7a97474a1a081))).map Grid.toRows)
private def box26864_0_gram4_run0 : Option (Grid 12) := box26864_0_gram4_run0Rows.map Grid.ofRows
private theorem box26864_0_gram4_run0_eq : (box26864_0_gram3_left.bind (run row26864Orientation.signs 8 0x74a07490a48070a890a7a97474a1a081)) = box26864_0_gram4_run0 := by decide +kernel

private theorem box26864_0_gram4_run : box26864_0_gram3_left.bind (run row26864Orientation.signs 8 0x74a07490a48070a890a7a97474a1a081) = box26864_0_gram4_run0 :=
  box26864_0_gram4_run0_eq

def box26864_0_gram4 : Tree 12 := .close 8 0x74a07490a48070a890a7a97474a1a081
private theorem box26864_0_gram4_checked : box26864_0_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_0_gram4_run (by decide +kernel)

private def box26864_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram3_right.bind (run row26864Orientation.signs 6 0xa49774a0a480a940a481a081))).map Grid.toRows)
private def box26864_0_gram5_run0 : Option (Grid 12) := box26864_0_gram5_run0Rows.map Grid.ofRows
private theorem box26864_0_gram5_run0_eq : (box26864_0_gram3_right.bind (run row26864Orientation.signs 6 0xa49774a0a480a940a481a081)) = box26864_0_gram5_run0 := by decide +kernel

private theorem box26864_0_gram5_run : box26864_0_gram3_right.bind (run row26864Orientation.signs 6 0xa49774a0a480a940a481a081) = box26864_0_gram5_run0 :=
  box26864_0_gram5_run0_eq

def box26864_0_gram5 : Tree 12 := .close 6 0xa49774a0a480a940a481a081
private theorem box26864_0_gram5_checked : box26864_0_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_0_gram5_run (by decide +kernel)

def box26864_0_gram3 : Tree 12 := .split 9 0x872182303210718021808270874090727081 1 10 (59357106998511) box26864_0_gram4 box26864_0_gram5
private theorem box26864_0_gram3_checked : box26864_0_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_0_gram3_run box26864_0_gram3_left_eq box26864_0_gram3_right_eq box26864_0_gram4_checked box26864_0_gram5_checked

private theorem box26864_0_gram6_run : box26864_0_gram2_right.bind (run row26864Orientation.signs 0 0x0) = box26864_0_gram2_right :=
  run_from_zero row26864Orientation.signs 0 box26864_0_gram2_right

private def box26864_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram2_right 0 0 1 10 (59357106998511) false).map Grid.toRows)
private def box26864_0_gram6_left : Option (Grid 12) := box26864_0_gram6_leftRows.map Grid.ofRows
private theorem box26864_0_gram6_left_eq : splitChild? row26864Orientation.signs box26864_0_gram2_right 0 0 1 10 (59357106998511) false = box26864_0_gram6_left := by decide +kernel

private def box26864_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram2_right 0 0 1 10 (59357106998511) true).map Grid.toRows)
private def box26864_0_gram6_right : Option (Grid 12) := box26864_0_gram6_rightRows.map Grid.ofRows
private theorem box26864_0_gram6_right_eq : splitChild? row26864Orientation.signs box26864_0_gram2_right 0 0 1 10 (59357106998511) true = box26864_0_gram6_right := by decide +kernel

private def box26864_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram6_left.bind (run row26864Orientation.signs 13 0x907292a1a97121a0a28790849871827091747081748087a1a081))).map Grid.toRows)
private def box26864_0_gram7_run0 : Option (Grid 12) := box26864_0_gram7_run0Rows.map Grid.ofRows
private theorem box26864_0_gram7_run0_eq : (box26864_0_gram6_left.bind (run row26864Orientation.signs 13 0x907292a1a97121a0a28790849871827091747081748087a1a081)) = box26864_0_gram7_run0 := by decide +kernel

private theorem box26864_0_gram7_run : box26864_0_gram6_left.bind (run row26864Orientation.signs 13 0x907292a1a97121a0a28790849871827091747081748087a1a081) = box26864_0_gram7_run0 :=
  box26864_0_gram7_run0_eq

def box26864_0_gram7 : Tree 12 := .close 13 0x907292a1a97121a0a28790849871827091747081748087a1a081
private theorem box26864_0_gram7_checked : box26864_0_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box26864_0_gram7_run (by decide +kernel)

private def box26864_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram6_right.bind (run row26864Orientation.signs 11 0xa28721808230321087a187a082a0a480218082a1a081))).map Grid.toRows)
private def box26864_0_gram8_run0 : Option (Grid 12) := box26864_0_gram8_run0Rows.map Grid.ofRows
private theorem box26864_0_gram8_run0_eq : (box26864_0_gram6_right.bind (run row26864Orientation.signs 11 0xa28721808230321087a187a082a0a480218082a1a081)) = box26864_0_gram8_run0 := by decide +kernel

private theorem box26864_0_gram8_run : box26864_0_gram6_right.bind (run row26864Orientation.signs 11 0xa28721808230321087a187a082a0a480218082a1a081) = box26864_0_gram8_run0 :=
  box26864_0_gram8_run0_eq

private def box26864_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram8_run0 0 0 1 7 (-70473124182179) false).map Grid.toRows)
private def box26864_0_gram8_left : Option (Grid 12) := box26864_0_gram8_leftRows.map Grid.ofRows
private theorem box26864_0_gram8_left_eq : splitChild? row26864Orientation.signs box26864_0_gram8_run0 0 0 1 7 (-70473124182179) false = box26864_0_gram8_left := by decide +kernel

private def box26864_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram8_run0 0 0 1 7 (-70473124182179) true).map Grid.toRows)
private def box26864_0_gram8_right : Option (Grid 12) := box26864_0_gram8_rightRows.map Grid.ofRows
private theorem box26864_0_gram8_right_eq : splitChild? row26864Orientation.signs box26864_0_gram8_run0 0 0 1 7 (-70473124182179) true = box26864_0_gram8_right := by decide +kernel

private def box26864_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram8_left.bind (run row26864Orientation.signs 11 0x9072708192312180827090a4a974917487a174a17081))).map Grid.toRows)
private def box26864_0_gram9_run0 : Option (Grid 12) := box26864_0_gram9_run0Rows.map Grid.ofRows
private theorem box26864_0_gram9_run0_eq : (box26864_0_gram8_left.bind (run row26864Orientation.signs 11 0x9072708192312180827090a4a974917487a174a17081)) = box26864_0_gram9_run0 := by decide +kernel

private theorem box26864_0_gram9_run : box26864_0_gram8_left.bind (run row26864Orientation.signs 11 0x9072708192312180827090a4a974917487a174a17081) = box26864_0_gram9_run0 :=
  box26864_0_gram9_run0_eq

def box26864_0_gram9 : Tree 12 := .close 11 0x9072708192312180827090a4a974917487a174a17081
private theorem box26864_0_gram9_checked : box26864_0_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box26864_0_gram9_run (by decide +kernel)

private def box26864_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram8_right.bind (run row26864Orientation.signs 16 0x429792a17481a971a27142a042802180827074a9a974917487a174817081a271))).map Grid.toRows)
private def box26864_0_gram10_run0 : Option (Grid 12) := box26864_0_gram10_run0Rows.map Grid.ofRows
private theorem box26864_0_gram10_run0_eq : (box26864_0_gram8_right.bind (run row26864Orientation.signs 16 0x429792a17481a971a27142a042802180827074a9a974917487a174817081a271)) = box26864_0_gram10_run0 := by decide +kernel

private theorem box26864_0_gram10_run : box26864_0_gram8_right.bind (run row26864Orientation.signs 16 0x429792a17481a971a27142a042802180827074a9a974917487a174817081a271) = box26864_0_gram10_run0 :=
  box26864_0_gram10_run0_eq

def box26864_0_gram10 : Tree 12 := .close 16 0x429792a17481a971a27142a042802180827074a9a974917487a174817081a271
private theorem box26864_0_gram10_checked : box26864_0_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box26864_0_gram10_run (by decide +kernel)

def box26864_0_gram8 : Tree 12 := .split 11 0xa28721808230321087a187a082a0a480218082a1a081 1 7 (-70473124182179) box26864_0_gram9 box26864_0_gram10
private theorem box26864_0_gram8_checked : box26864_0_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_0_gram8_run box26864_0_gram8_left_eq box26864_0_gram8_right_eq box26864_0_gram9_checked box26864_0_gram10_checked

def box26864_0_gram6 : Tree 12 := .split 0 0x0 1 10 (59357106998511) box26864_0_gram7 box26864_0_gram8
private theorem box26864_0_gram6_checked : box26864_0_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_0_gram6_run box26864_0_gram6_left_eq box26864_0_gram6_right_eq box26864_0_gram7_checked box26864_0_gram8_checked

def box26864_0_gram2 : Tree 12 := .split 2 0xa083a341 1 7 (-106581072380075) box26864_0_gram3 box26864_0_gram6
private theorem box26864_0_gram2_checked : box26864_0_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_0_gram2_run box26864_0_gram2_left_eq box26864_0_gram2_right_eq box26864_0_gram3_checked box26864_0_gram6_checked

private def box26864_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram1_right.bind (run row26864Orientation.signs 23 0x542052104210429792b650a4b984a05454a354a1b481a340b210b4a8b0a8b1a5a184a084ba53ba81a381a451a041))).map Grid.toRows)
private def box26864_0_gram11_run0 : Option (Grid 12) := box26864_0_gram11_run0Rows.map Grid.ofRows
private theorem box26864_0_gram11_run0_eq : (box26864_0_gram1_right.bind (run row26864Orientation.signs 23 0x542052104210429792b650a4b984a05454a354a1b481a340b210b4a8b0a8b1a5a184a084ba53ba81a381a451a041)) = box26864_0_gram11_run0 := by decide +kernel

private theorem box26864_0_gram11_run : box26864_0_gram1_right.bind (run row26864Orientation.signs 23 0x542052104210429792b650a4b984a05454a354a1b481a340b210b4a8b0a8b1a5a184a084ba53ba81a381a451a041) = box26864_0_gram11_run0 :=
  box26864_0_gram11_run0_eq

def box26864_0_gram11 : Tree 12 := .close 23 0x542052104210429792b650a4b984a05454a354a1b481a340b210b4a8b0a8b1a5a184a084ba53ba81a381a451a041
private theorem box26864_0_gram11_checked : box26864_0_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_0_gram11_run (by decide +kernel)

def box26864_0_gram1 : Tree 12 := .split 2 0x87407081 1 10 (105104335923112) box26864_0_gram2 box26864_0_gram11
private theorem box26864_0_gram1_checked : box26864_0_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_0_gram1_run box26864_0_gram1_left_eq box26864_0_gram1_right_eq box26864_0_gram2_checked box26864_0_gram11_checked

private def box26864_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram0_right.bind (run row26864Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box26864_0_gram12_run0 : Option (Grid 12) := box26864_0_gram12_run0Rows.map Grid.ofRows
private theorem box26864_0_gram12_run0_eq : (box26864_0_gram0_right.bind (run row26864Orientation.signs 1 0x71a4)) = box26864_0_gram12_run0 := by decide +kernel

private theorem box26864_0_gram12_run : box26864_0_gram0_right.bind (run row26864Orientation.signs 1 0x71a4) = box26864_0_gram12_run0 :=
  box26864_0_gram12_run0_eq

private def box26864_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram12_run0 0 0 1 7 (37789002143837) false).map Grid.toRows)
private def box26864_0_gram12_left : Option (Grid 12) := box26864_0_gram12_leftRows.map Grid.ofRows
private theorem box26864_0_gram12_left_eq : splitChild? row26864Orientation.signs box26864_0_gram12_run0 0 0 1 7 (37789002143837) false = box26864_0_gram12_left := by decide +kernel

private def box26864_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram12_run0 0 0 1 7 (37789002143837) true).map Grid.toRows)
private def box26864_0_gram12_right : Option (Grid 12) := box26864_0_gram12_rightRows.map Grid.ofRows
private theorem box26864_0_gram12_right_eq : splitChild? row26864Orientation.signs box26864_0_gram12_run0 0 0 1 7 (37789002143837) true = box26864_0_gram12_right := by decide +kernel

private def box26864_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram12_left.bind (run row26864Orientation.signs 5 0x9174a072748170818741))).map Grid.toRows)
private def box26864_0_gram13_run0 : Option (Grid 12) := box26864_0_gram13_run0Rows.map Grid.ofRows
private theorem box26864_0_gram13_run0_eq : (box26864_0_gram12_left.bind (run row26864Orientation.signs 5 0x9174a072748170818741)) = box26864_0_gram13_run0 := by decide +kernel

private theorem box26864_0_gram13_run : box26864_0_gram12_left.bind (run row26864Orientation.signs 5 0x9174a072748170818741) = box26864_0_gram13_run0 :=
  box26864_0_gram13_run0_eq

private def box26864_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram13_run0 0 0 1 10 (75509717342441) false).map Grid.toRows)
private def box26864_0_gram13_left : Option (Grid 12) := box26864_0_gram13_leftRows.map Grid.ofRows
private theorem box26864_0_gram13_left_eq : splitChild? row26864Orientation.signs box26864_0_gram13_run0 0 0 1 10 (75509717342441) false = box26864_0_gram13_left := by decide +kernel

private def box26864_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram13_run0 0 0 1 10 (75509717342441) true).map Grid.toRows)
private def box26864_0_gram13_right : Option (Grid 12) := box26864_0_gram13_rightRows.map Grid.ofRows
private theorem box26864_0_gram13_right_eq : splitChild? row26864Orientation.signs box26864_0_gram13_run0 0 0 1 10 (75509717342441) true = box26864_0_gram13_right := by decide +kernel

private def box26864_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram13_left.bind (run row26864Orientation.signs 12 0xa27121a0a2712130a2874283328082707081a48087a1a081))).map Grid.toRows)
private def box26864_0_gram14_run0 : Option (Grid 12) := box26864_0_gram14_run0Rows.map Grid.ofRows
private theorem box26864_0_gram14_run0_eq : (box26864_0_gram13_left.bind (run row26864Orientation.signs 12 0xa27121a0a2712130a2874283328082707081a48087a1a081)) = box26864_0_gram14_run0 := by decide +kernel

private theorem box26864_0_gram14_run : box26864_0_gram13_left.bind (run row26864Orientation.signs 12 0xa27121a0a2712130a2874283328082707081a48087a1a081) = box26864_0_gram14_run0 :=
  box26864_0_gram14_run0_eq

private def box26864_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram14_run0 0 0 1 7 (1711913079777) false).map Grid.toRows)
private def box26864_0_gram14_left : Option (Grid 12) := box26864_0_gram14_leftRows.map Grid.ofRows
private theorem box26864_0_gram14_left_eq : splitChild? row26864Orientation.signs box26864_0_gram14_run0 0 0 1 7 (1711913079777) false = box26864_0_gram14_left := by decide +kernel

private def box26864_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_0_gram14_run0 0 0 1 7 (1711913079777) true).map Grid.toRows)
private def box26864_0_gram14_right : Option (Grid 12) := box26864_0_gram14_rightRows.map Grid.ofRows
private theorem box26864_0_gram14_right_eq : splitChild? row26864Orientation.signs box26864_0_gram14_run0 0 0 1 7 (1711913079777) true = box26864_0_gram14_right := by decide +kernel

private def box26864_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram14_left.bind (run row26864Orientation.signs 9 0xa27121a0a240429792a17481a971a27121a0))).map Grid.toRows)
private def box26864_0_gram15_run0 : Option (Grid 12) := box26864_0_gram15_run0Rows.map Grid.ofRows
private theorem box26864_0_gram15_run0_eq : (box26864_0_gram14_left.bind (run row26864Orientation.signs 9 0xa27121a0a240429792a17481a971a27121a0)) = box26864_0_gram15_run0 := by decide +kernel

private theorem box26864_0_gram15_run : box26864_0_gram14_left.bind (run row26864Orientation.signs 9 0xa27121a0a240429792a17481a971a27121a0) = box26864_0_gram15_run0 :=
  box26864_0_gram15_run0_eq

def box26864_0_gram15 : Tree 12 := .close 9 0xa27121a0a240429792a17481a971a27121a0
private theorem box26864_0_gram15_checked : box26864_0_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box26864_0_gram15_run (by decide +kernel)

private def box26864_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram14_right.bind (run row26864Orientation.signs 32 0x986292818271869091802180984098208296907287a192a19081a971a271984182a0a980a180918098409174a072907292a174817081a971a2712180827082a7917487a174817081))).map Grid.toRows)
private def box26864_0_gram16_run0 : Option (Grid 12) := box26864_0_gram16_run0Rows.map Grid.ofRows
private theorem box26864_0_gram16_run0_eq : (box26864_0_gram14_right.bind (run row26864Orientation.signs 32 0x986292818271869091802180984098208296907287a192a19081a971a271984182a0a980a180918098409174a072907292a174817081a971a2712180827082a7917487a174817081)) = box26864_0_gram16_run0 := by decide +kernel

private def box26864_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram16_run0.bind (run row26864Orientation.signs 4 0x9862928182718690))).map Grid.toRows)
private def box26864_0_gram16_run32 : Option (Grid 12) := box26864_0_gram16_run32Rows.map Grid.ofRows
private theorem box26864_0_gram16_run32_eq : (box26864_0_gram16_run0.bind (run row26864Orientation.signs 4 0x9862928182718690)) = box26864_0_gram16_run32 := by decide +kernel

private theorem box26864_0_gram16_run : box26864_0_gram14_right.bind (run row26864Orientation.signs 36 0x986292818271869091802180984098208296907287a192a19081a971a271984182a0a980a180918098409174a072907292a174817081a971a2712180827082a7917487a174817081) = box26864_0_gram16_run32 :=
  run_from_eq row26864Orientation.signs 32 4 0x986292818271869091802180984098208296907287a192a19081a971a271984182a0a980a180918098409174a072907292a174817081a971a2712180827082a7917487a174817081 box26864_0_gram16_run0_eq (box26864_0_gram16_run32_eq)

def box26864_0_gram16 : Tree 12 := .close 36 0x986292818271869091802180984098208296907287a192a19081a971a271984182a0a980a180918098409174a072907292a174817081a971a2712180827082a7917487a174817081
private theorem box26864_0_gram16_checked : box26864_0_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box26864_0_gram16_run (by decide +kernel)

def box26864_0_gram14 : Tree 12 := .split 12 0xa27121a0a2712130a2874283328082707081a48087a1a081 1 7 (1711913079777) box26864_0_gram15 box26864_0_gram16
private theorem box26864_0_gram14_checked : box26864_0_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box26864_0_gram14_run box26864_0_gram14_left_eq box26864_0_gram14_right_eq box26864_0_gram15_checked box26864_0_gram16_checked

private def box26864_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram13_right.bind (run row26864Orientation.signs 32 0x92b6b296b981b2819281984182a091802180984082303210a072907270819231218087408230b2103210b0a891a4917470a2748182a0a480218082a7a287b1a5a07287a1ba81a0817081a1808740))).map Grid.toRows)
private def box26864_0_gram17_run0 : Option (Grid 12) := box26864_0_gram17_run0Rows.map Grid.ofRows
private theorem box26864_0_gram17_run0_eq : (box26864_0_gram13_right.bind (run row26864Orientation.signs 32 0x92b6b296b981b2819281984182a091802180984082303210a072907270819231218087408230b2103210b0a891a4917470a2748182a0a480218082a7a287b1a5a07287a1ba81a0817081a1808740)) = box26864_0_gram17_run0 := by decide +kernel

private def box26864_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram17_run0.bind (run row26864Orientation.signs 7 0x92b6b296b981b2819281984182a0))).map Grid.toRows)
private def box26864_0_gram17_run32 : Option (Grid 12) := box26864_0_gram17_run32Rows.map Grid.ofRows
private theorem box26864_0_gram17_run32_eq : (box26864_0_gram17_run0.bind (run row26864Orientation.signs 7 0x92b6b296b981b2819281984182a0)) = box26864_0_gram17_run32 := by decide +kernel

private theorem box26864_0_gram17_run : box26864_0_gram13_right.bind (run row26864Orientation.signs 39 0x92b6b296b981b2819281984182a091802180984082303210a072907270819231218087408230b2103210b0a891a4917470a2748182a0a480218082a7a287b1a5a07287a1ba81a0817081a1808740) = box26864_0_gram17_run32 :=
  run_from_eq row26864Orientation.signs 32 7 0x92b6b296b981b2819281984182a091802180984082303210a072907270819231218087408230b2103210b0a891a4917470a2748182a0a480218082a7a287b1a5a07287a1ba81a0817081a1808740 box26864_0_gram17_run0_eq (box26864_0_gram17_run32_eq)

def box26864_0_gram17 : Tree 12 := .close 39 0x92b6b296b981b2819281984182a091802180984082303210a072907270819231218087408230b2103210b0a891a4917470a2748182a0a480218082a7a287b1a5a07287a1ba81a0817081a1808740
private theorem box26864_0_gram17_checked : box26864_0_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box26864_0_gram17_run (by decide +kernel)

def box26864_0_gram13 : Tree 12 := .split 5 0x9174a072748170818741 1 10 (75509717342441) box26864_0_gram14 box26864_0_gram17
private theorem box26864_0_gram13_checked : box26864_0_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box26864_0_gram13_run box26864_0_gram13_left_eq box26864_0_gram13_right_eq box26864_0_gram14_checked box26864_0_gram17_checked

private def box26864_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_0_gram12_right.bind (run row26864Orientation.signs 7 0x812082a721a7a287827187418710))).map Grid.toRows)
private def box26864_0_gram18_run0 : Option (Grid 12) := box26864_0_gram18_run0Rows.map Grid.ofRows
private theorem box26864_0_gram18_run0_eq : (box26864_0_gram12_right.bind (run row26864Orientation.signs 7 0x812082a721a7a287827187418710)) = box26864_0_gram18_run0 := by decide +kernel

private theorem box26864_0_gram18_run : box26864_0_gram12_right.bind (run row26864Orientation.signs 7 0x812082a721a7a287827187418710) = box26864_0_gram18_run0 :=
  box26864_0_gram18_run0_eq

def box26864_0_gram18 : Tree 12 := .close 7 0x812082a721a7a287827187418710
private theorem box26864_0_gram18_checked : box26864_0_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box26864_0_gram18_run (by decide +kernel)

def box26864_0_gram12 : Tree 12 := .split 1 0x71a4 1 7 (37789002143837) box26864_0_gram13 box26864_0_gram18
private theorem box26864_0_gram12_checked : box26864_0_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_0_gram12_run box26864_0_gram12_left_eq box26864_0_gram12_right_eq box26864_0_gram13_checked box26864_0_gram18_checked

def box26864_0_gram0 : Tree 12 := .split 10 0x823032102130321074a9a1849043804380412130 1 7 (-34365175984282) box26864_0_gram1 box26864_0_gram12
private theorem box26864_0_gram0_checked : box26864_0_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_0_start = true :=
  Tree.checkToFrom_split_eq box26864_0_gram0_run box26864_0_gram0_left_eq box26864_0_gram0_right_eq box26864_0_gram1_checked box26864_0_gram12_checked

def box26864_0 : CoherenceTree 12 := .box box26864_0_gram0

theorem box26864_0_checked : box26864_0.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box26864_0_gram0)
    box26864_0_start_eq box26864_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
