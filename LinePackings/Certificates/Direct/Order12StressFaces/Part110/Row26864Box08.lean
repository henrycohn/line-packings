module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box26864_8_start : Option (Grid 12) := box26864_8_startRows.map Grid.ofRows
private theorem box26864_8_start_eq : (some (angleStart row26864Pattern row26864Cuts (206743370393976, 207112806300908))) = box26864_8_start := by decide +kernel

private def box26864_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_start.bind (run row26864Orientation.signs 8 0x82302130321090438043a08180412130))).map Grid.toRows)
private def box26864_8_gram0_run0 : Option (Grid 12) := box26864_8_gram0_run0Rows.map Grid.ofRows
private theorem box26864_8_gram0_run0_eq : (box26864_8_start.bind (run row26864Orientation.signs 8 0x82302130321090438043a08180412130)) = box26864_8_gram0_run0 := by decide +kernel

private theorem box26864_8_gram0_run : box26864_8_start.bind (run row26864Orientation.signs 8 0x82302130321090438043a08180412130) = box26864_8_gram0_run0 :=
  box26864_8_gram0_run0_eq

private def box26864_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram0_run0 0 0 1 7 (-41813234539012) false).map Grid.toRows)
private def box26864_8_gram0_left : Option (Grid 12) := box26864_8_gram0_leftRows.map Grid.ofRows
private theorem box26864_8_gram0_left_eq : splitChild? row26864Orientation.signs box26864_8_gram0_run0 0 0 1 7 (-41813234539012) false = box26864_8_gram0_left := by decide +kernel

private def box26864_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram0_run0 0 0 1 7 (-41813234539012) true).map Grid.toRows)
private def box26864_8_gram0_right : Option (Grid 12) := box26864_8_gram0_rightRows.map Grid.ofRows
private theorem box26864_8_gram0_right_eq : splitChild? row26864Orientation.signs box26864_8_gram0_run0 0 0 1 7 (-41813234539012) true = box26864_8_gram0_right := by decide +kernel

private def box26864_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram0_left.bind (run row26864Orientation.signs 2 0x87407081))).map Grid.toRows)
private def box26864_8_gram1_run0 : Option (Grid 12) := box26864_8_gram1_run0Rows.map Grid.ofRows
private theorem box26864_8_gram1_run0_eq : (box26864_8_gram0_left.bind (run row26864Orientation.signs 2 0x87407081)) = box26864_8_gram1_run0 := by decide +kernel

private theorem box26864_8_gram1_run : box26864_8_gram0_left.bind (run row26864Orientation.signs 2 0x87407081) = box26864_8_gram1_run0 :=
  box26864_8_gram1_run0_eq

private def box26864_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram1_run0 0 0 1 10 (103734510759302) false).map Grid.toRows)
private def box26864_8_gram1_left : Option (Grid 12) := box26864_8_gram1_leftRows.map Grid.ofRows
private theorem box26864_8_gram1_left_eq : splitChild? row26864Orientation.signs box26864_8_gram1_run0 0 0 1 10 (103734510759302) false = box26864_8_gram1_left := by decide +kernel

private def box26864_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram1_run0 0 0 1 10 (103734510759302) true).map Grid.toRows)
private def box26864_8_gram1_right : Option (Grid 12) := box26864_8_gram1_rightRows.map Grid.ofRows
private theorem box26864_8_gram1_right_eq : splitChild? row26864Orientation.signs box26864_8_gram1_run0 0 0 1 10 (103734510759302) true = box26864_8_gram1_right := by decide +kernel

private def box26864_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341))).map Grid.toRows)
private def box26864_8_gram2_run0 : Option (Grid 12) := box26864_8_gram2_run0Rows.map Grid.ofRows
private theorem box26864_8_gram2_run0_eq : (box26864_8_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341)) = box26864_8_gram2_run0 := by decide +kernel

private theorem box26864_8_gram2_run : box26864_8_gram1_left.bind (run row26864Orientation.signs 2 0xa083a341) = box26864_8_gram2_run0 :=
  box26864_8_gram2_run0_eq

private def box26864_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram2_run0 0 0 1 7 (-104647401739910) false).map Grid.toRows)
private def box26864_8_gram2_left : Option (Grid 12) := box26864_8_gram2_leftRows.map Grid.ofRows
private theorem box26864_8_gram2_left_eq : splitChild? row26864Orientation.signs box26864_8_gram2_run0 0 0 1 7 (-104647401739910) false = box26864_8_gram2_left := by decide +kernel

private def box26864_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram2_run0 0 0 1 7 (-104647401739910) true).map Grid.toRows)
private def box26864_8_gram2_right : Option (Grid 12) := box26864_8_gram2_rightRows.map Grid.ofRows
private theorem box26864_8_gram2_right_eq : splitChild? row26864Orientation.signs box26864_8_gram2_run0 0 0 1 7 (-104647401739910) true = box26864_8_gram2_right := by decide +kernel

private def box26864_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram2_left.bind (run row26864Orientation.signs 8 0x82304210321071802180827090727081))).map Grid.toRows)
private def box26864_8_gram3_run0 : Option (Grid 12) := box26864_8_gram3_run0Rows.map Grid.ofRows
private theorem box26864_8_gram3_run0_eq : (box26864_8_gram2_left.bind (run row26864Orientation.signs 8 0x82304210321071802180827090727081)) = box26864_8_gram3_run0 := by decide +kernel

private theorem box26864_8_gram3_run : box26864_8_gram2_left.bind (run row26864Orientation.signs 8 0x82304210321071802180827090727081) = box26864_8_gram3_run0 :=
  box26864_8_gram3_run0_eq

private def box26864_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram3_run0 0 0 1 10 (62982772578697) false).map Grid.toRows)
private def box26864_8_gram3_left : Option (Grid 12) := box26864_8_gram3_leftRows.map Grid.ofRows
private theorem box26864_8_gram3_left_eq : splitChild? row26864Orientation.signs box26864_8_gram3_run0 0 0 1 10 (62982772578697) false = box26864_8_gram3_left := by decide +kernel

private def box26864_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram3_run0 0 0 1 10 (62982772578697) true).map Grid.toRows)
private def box26864_8_gram3_right : Option (Grid 12) := box26864_8_gram3_rightRows.map Grid.ofRows
private theorem box26864_8_gram3_right_eq : splitChild? row26864Orientation.signs box26864_8_gram3_run0 0 0 1 10 (62982772578697) true = box26864_8_gram3_right := by decide +kernel

private def box26864_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram3_left.bind (run row26864Orientation.signs 10 0x90877094907487a074a0984074a990a7a081a041))).map Grid.toRows)
private def box26864_8_gram4_run0 : Option (Grid 12) := box26864_8_gram4_run0Rows.map Grid.ofRows
private theorem box26864_8_gram4_run0_eq : (box26864_8_gram3_left.bind (run row26864Orientation.signs 10 0x90877094907487a074a0984074a990a7a081a041)) = box26864_8_gram4_run0 := by decide +kernel

private theorem box26864_8_gram4_run : box26864_8_gram3_left.bind (run row26864Orientation.signs 10 0x90877094907487a074a0984074a990a7a081a041) = box26864_8_gram4_run0 :=
  box26864_8_gram4_run0_eq

def box26864_8_gram4 : Tree 12 := .close 10 0x90877094907487a074a0984074a990a7a081a041
private theorem box26864_8_gram4_checked : box26864_8_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_8_gram4_run (by decide +kernel)

private def box26864_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram3_right.bind (run row26864Orientation.signs 21 0x324042973297738192814231748021809840734098a491a490a4a974734187a074a0a48074a9a081a051))).map Grid.toRows)
private def box26864_8_gram5_run0 : Option (Grid 12) := box26864_8_gram5_run0Rows.map Grid.ofRows
private theorem box26864_8_gram5_run0_eq : (box26864_8_gram3_right.bind (run row26864Orientation.signs 21 0x324042973297738192814231748021809840734098a491a490a4a974734187a074a0a48074a9a081a051)) = box26864_8_gram5_run0 := by decide +kernel

private theorem box26864_8_gram5_run : box26864_8_gram3_right.bind (run row26864Orientation.signs 21 0x324042973297738192814231748021809840734098a491a490a4a974734187a074a0a48074a9a081a051) = box26864_8_gram5_run0 :=
  box26864_8_gram5_run0_eq

def box26864_8_gram5 : Tree 12 := .close 21 0x324042973297738192814231748021809840734098a491a490a4a974734187a074a0a48074a9a081a051
private theorem box26864_8_gram5_checked : box26864_8_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_8_gram5_run (by decide +kernel)

def box26864_8_gram3 : Tree 12 := .split 8 0x82304210321071802180827090727081 1 10 (62982772578697) box26864_8_gram4 box26864_8_gram5
private theorem box26864_8_gram3_checked : box26864_8_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_8_gram3_run box26864_8_gram3_left_eq box26864_8_gram3_right_eq box26864_8_gram4_checked box26864_8_gram5_checked

private theorem box26864_8_gram6_run : box26864_8_gram2_right.bind (run row26864Orientation.signs 0 0x0) = box26864_8_gram2_right :=
  run_from_zero row26864Orientation.signs 0 box26864_8_gram2_right

private def box26864_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram2_right 0 0 1 10 (62982772578697) false).map Grid.toRows)
private def box26864_8_gram6_left : Option (Grid 12) := box26864_8_gram6_leftRows.map Grid.ofRows
private theorem box26864_8_gram6_left_eq : splitChild? row26864Orientation.signs box26864_8_gram2_right 0 0 1 10 (62982772578697) false = box26864_8_gram6_left := by decide +kernel

private def box26864_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram2_right 0 0 1 10 (62982772578697) true).map Grid.toRows)
private def box26864_8_gram6_right : Option (Grid 12) := box26864_8_gram6_rightRows.map Grid.ofRows
private theorem box26864_8_gram6_right_eq : splitChild? row26864Orientation.signs box26864_8_gram2_right 0 0 1 10 (62982772578697) true = box26864_8_gram6_right := by decide +kernel

private def box26864_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram6_left.bind (run row26864Orientation.signs 32 0x9072704292a042a07490429790a470949084907292a1a971987174a9a287a974917474802180827082304210321074a991a4a9747081a4807480218074a9a98387a182a1a381a081a341a041))).map Grid.toRows)
private def box26864_8_gram7_run0 : Option (Grid 12) := box26864_8_gram7_run0Rows.map Grid.ofRows
private theorem box26864_8_gram7_run0_eq : (box26864_8_gram6_left.bind (run row26864Orientation.signs 32 0x9072704292a042a07490429790a470949084907292a1a971987174a9a287a974917474802180827082304210321074a991a4a9747081a4807480218074a9a98387a182a1a381a081a341a041)) = box26864_8_gram7_run0 := by decide +kernel

private def box26864_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram7_run0.bind (run row26864Orientation.signs 6 0x9072704292a042a074904297))).map Grid.toRows)
private def box26864_8_gram7_run32 : Option (Grid 12) := box26864_8_gram7_run32Rows.map Grid.ofRows
private theorem box26864_8_gram7_run32_eq : (box26864_8_gram7_run0.bind (run row26864Orientation.signs 6 0x9072704292a042a074904297)) = box26864_8_gram7_run32 := by decide +kernel

private theorem box26864_8_gram7_run : box26864_8_gram6_left.bind (run row26864Orientation.signs 38 0x9072704292a042a07490429790a470949084907292a1a971987174a9a287a974917474802180827082304210321074a991a4a9747081a4807480218074a9a98387a182a1a381a081a341a041) = box26864_8_gram7_run32 :=
  run_from_eq row26864Orientation.signs 32 6 0x9072704292a042a07490429790a470949084907292a1a971987174a9a287a974917474802180827082304210321074a991a4a9747081a4807480218074a9a98387a182a1a381a081a341a041 box26864_8_gram7_run0_eq (box26864_8_gram7_run32_eq)

def box26864_8_gram7 : Tree 12 := .close 38 0x9072704292a042a07490429790a470949084907292a1a971987174a9a287a974917474802180827082304210321074a991a4a9747081a4807480218074a9a98387a182a1a381a081a341a041
private theorem box26864_8_gram7_checked : box26864_8_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box26864_8_gram7_run (by decide +kernel)

private def box26864_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram6_right.bind (run row26864Orientation.signs 13 0x21808230321098a491a487a187a082a0a480218082a1a081a051))).map Grid.toRows)
private def box26864_8_gram8_run0 : Option (Grid 12) := box26864_8_gram8_run0Rows.map Grid.ofRows
private theorem box26864_8_gram8_run0_eq : (box26864_8_gram6_right.bind (run row26864Orientation.signs 13 0x21808230321098a491a487a187a082a0a480218082a1a081a051)) = box26864_8_gram8_run0 := by decide +kernel

private theorem box26864_8_gram8_run : box26864_8_gram6_right.bind (run row26864Orientation.signs 13 0x21808230321098a491a487a187a082a0a480218082a1a081a051) = box26864_8_gram8_run0 :=
  box26864_8_gram8_run0_eq

private def box26864_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram8_run0 0 0 1 7 (-73230318139461) false).map Grid.toRows)
private def box26864_8_gram8_left : Option (Grid 12) := box26864_8_gram8_leftRows.map Grid.ofRows
private theorem box26864_8_gram8_left_eq : splitChild? row26864Orientation.signs box26864_8_gram8_run0 0 0 1 7 (-73230318139461) false = box26864_8_gram8_left := by decide +kernel

private def box26864_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram8_run0 0 0 1 7 (-73230318139461) true).map Grid.toRows)
private def box26864_8_gram8_right : Option (Grid 12) := box26864_8_gram8_rightRows.map Grid.ofRows
private theorem box26864_8_gram8_right_eq : splitChild? row26864Orientation.signs box26864_8_gram8_run0 0 0 1 7 (-73230318139461) true = box26864_8_gram8_right := by decide +kernel

private def box26864_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram8_left.bind (run row26864Orientation.signs 14 0x7094908490729281987090a4a974917490727481708174a987a1a971))).map Grid.toRows)
private def box26864_8_gram9_run0 : Option (Grid 12) := box26864_8_gram9_run0Rows.map Grid.ofRows
private theorem box26864_8_gram9_run0_eq : (box26864_8_gram8_left.bind (run row26864Orientation.signs 14 0x7094908490729281987090a4a974917490727481708174a987a1a971)) = box26864_8_gram9_run0 := by decide +kernel

private theorem box26864_8_gram9_run : box26864_8_gram8_left.bind (run row26864Orientation.signs 14 0x7094908490729281987090a4a974917490727481708174a987a1a971) = box26864_8_gram9_run0 :=
  box26864_8_gram9_run0_eq

def box26864_8_gram9 : Tree 12 := .close 14 0x7094908490729281987090a4a974917490727481708174a987a1a971
private theorem box26864_8_gram9_checked : box26864_8_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box26864_8_gram9_run (by decide +kernel)

private def box26864_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram8_right.bind (run row26864Orientation.signs 11 0xa497a98098409072928170812180917487a174818271))).map Grid.toRows)
private def box26864_8_gram10_run0 : Option (Grid 12) := box26864_8_gram10_run0Rows.map Grid.ofRows
private theorem box26864_8_gram10_run0_eq : (box26864_8_gram8_right.bind (run row26864Orientation.signs 11 0xa497a98098409072928170812180917487a174818271)) = box26864_8_gram10_run0 := by decide +kernel

private theorem box26864_8_gram10_run : box26864_8_gram8_right.bind (run row26864Orientation.signs 11 0xa497a98098409072928170812180917487a174818271) = box26864_8_gram10_run0 :=
  box26864_8_gram10_run0_eq

def box26864_8_gram10 : Tree 12 := .close 11 0xa497a98098409072928170812180917487a174818271
private theorem box26864_8_gram10_checked : box26864_8_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box26864_8_gram10_run (by decide +kernel)

def box26864_8_gram8 : Tree 12 := .split 13 0x21808230321098a491a487a187a082a0a480218082a1a081a051 1 7 (-73230318139461) box26864_8_gram9 box26864_8_gram10
private theorem box26864_8_gram8_checked : box26864_8_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_8_gram8_run box26864_8_gram8_left_eq box26864_8_gram8_right_eq box26864_8_gram9_checked box26864_8_gram10_checked

def box26864_8_gram6 : Tree 12 := .split 0 0x0 1 10 (62982772578697) box26864_8_gram7 box26864_8_gram8
private theorem box26864_8_gram6_checked : box26864_8_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_8_gram6_run box26864_8_gram6_left_eq box26864_8_gram6_right_eq box26864_8_gram7_checked box26864_8_gram8_checked

def box26864_8_gram2 : Tree 12 := .split 2 0xa083a341 1 7 (-104647401739910) box26864_8_gram3 box26864_8_gram6
private theorem box26864_8_gram2_checked : box26864_8_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_8_gram2_run box26864_8_gram2_left_eq box26864_8_gram2_right_eq box26864_8_gram3_checked box26864_8_gram6_checked

private def box26864_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram1_right.bind (run row26864Orientation.signs 10 0x40a550a4a05454a354a1a381a184a084a451a041))).map Grid.toRows)
private def box26864_8_gram11_run0 : Option (Grid 12) := box26864_8_gram11_run0Rows.map Grid.ofRows
private theorem box26864_8_gram11_run0_eq : (box26864_8_gram1_right.bind (run row26864Orientation.signs 10 0x40a550a4a05454a354a1a381a184a084a451a041)) = box26864_8_gram11_run0 := by decide +kernel

private theorem box26864_8_gram11_run : box26864_8_gram1_right.bind (run row26864Orientation.signs 10 0x40a550a4a05454a354a1a381a184a084a451a041) = box26864_8_gram11_run0 :=
  box26864_8_gram11_run0_eq

def box26864_8_gram11 : Tree 12 := .close 10 0x40a550a4a05454a354a1a381a184a084a451a041
private theorem box26864_8_gram11_checked : box26864_8_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_8_gram11_run (by decide +kernel)

def box26864_8_gram1 : Tree 12 := .split 2 0x87407081 1 10 (103734510759302) box26864_8_gram2 box26864_8_gram11
private theorem box26864_8_gram1_checked : box26864_8_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_8_gram1_run box26864_8_gram1_left_eq box26864_8_gram1_right_eq box26864_8_gram2_checked box26864_8_gram11_checked

private def box26864_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram0_right.bind (run row26864Orientation.signs 2 0x71a44210))).map Grid.toRows)
private def box26864_8_gram12_run0 : Option (Grid 12) := box26864_8_gram12_run0Rows.map Grid.ofRows
private theorem box26864_8_gram12_run0_eq : (box26864_8_gram0_right.bind (run row26864Orientation.signs 2 0x71a44210)) = box26864_8_gram12_run0 := by decide +kernel

private theorem box26864_8_gram12_run : box26864_8_gram0_right.bind (run row26864Orientation.signs 2 0x71a44210) = box26864_8_gram12_run0 :=
  box26864_8_gram12_run0_eq

private def box26864_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram12_run0 0 0 1 7 (21150503768111) false).map Grid.toRows)
private def box26864_8_gram12_left : Option (Grid 12) := box26864_8_gram12_leftRows.map Grid.ofRows
private theorem box26864_8_gram12_left_eq : splitChild? row26864Orientation.signs box26864_8_gram12_run0 0 0 1 7 (21150503768111) false = box26864_8_gram12_left := by decide +kernel

private def box26864_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram12_run0 0 0 1 7 (21150503768111) true).map Grid.toRows)
private def box26864_8_gram12_right : Option (Grid 12) := box26864_8_gram12_rightRows.map Grid.ofRows
private theorem box26864_8_gram12_right_eq : splitChild? row26864Orientation.signs box26864_8_gram12_run0 0 0 1 7 (21150503768111) true = box26864_8_gram12_right := by decide +kernel

private def box26864_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram12_left.bind (run row26864Orientation.signs 11 0xa07270812180874082a0a07270818740917474817081))).map Grid.toRows)
private def box26864_8_gram13_run0 : Option (Grid 12) := box26864_8_gram13_run0Rows.map Grid.ofRows
private theorem box26864_8_gram13_run0_eq : (box26864_8_gram12_left.bind (run row26864Orientation.signs 11 0xa07270812180874082a0a07270818740917474817081)) = box26864_8_gram13_run0 := by decide +kernel

private theorem box26864_8_gram13_run : box26864_8_gram12_left.bind (run row26864Orientation.signs 11 0xa07270812180874082a0a07270818740917474817081) = box26864_8_gram13_run0 :=
  box26864_8_gram13_run0_eq

private def box26864_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram13_run0 0 0 1 10 (81992526699170) false).map Grid.toRows)
private def box26864_8_gram13_left : Option (Grid 12) := box26864_8_gram13_leftRows.map Grid.ofRows
private theorem box26864_8_gram13_left_eq : splitChild? row26864Orientation.signs box26864_8_gram13_run0 0 0 1 10 (81992526699170) false = box26864_8_gram13_left := by decide +kernel

private def box26864_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram13_run0 0 0 1 10 (81992526699170) true).map Grid.toRows)
private def box26864_8_gram13_right : Option (Grid 12) := box26864_8_gram13_rightRows.map Grid.ofRows
private theorem box26864_8_gram13_right_eq : splitChild? row26864Orientation.signs box26864_8_gram13_run0 0 0 1 10 (81992526699170) true = box26864_8_gram13_right := by decide +kernel

private def box26864_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram13_left.bind (run row26864Orientation.signs 9 0x82a0a2712180a287827182a0a48087a1a081))).map Grid.toRows)
private def box26864_8_gram14_run0 : Option (Grid 12) := box26864_8_gram14_run0Rows.map Grid.ofRows
private theorem box26864_8_gram14_run0_eq : (box26864_8_gram13_left.bind (run row26864Orientation.signs 9 0x82a0a2712180a287827182a0a48087a1a081)) = box26864_8_gram14_run0 := by decide +kernel

private theorem box26864_8_gram14_run : box26864_8_gram13_left.bind (run row26864Orientation.signs 9 0x82a0a2712180a287827182a0a48087a1a081) = box26864_8_gram14_run0 :=
  box26864_8_gram14_run0_eq

private def box26864_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram14_run0 0 0 1 7 (-10331365385451) false).map Grid.toRows)
private def box26864_8_gram14_left : Option (Grid 12) := box26864_8_gram14_leftRows.map Grid.ofRows
private theorem box26864_8_gram14_left_eq : splitChild? row26864Orientation.signs box26864_8_gram14_run0 0 0 1 7 (-10331365385451) false = box26864_8_gram14_left := by decide +kernel

private def box26864_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_8_gram14_run0 0 0 1 7 (-10331365385451) true).map Grid.toRows)
private def box26864_8_gram14_right : Option (Grid 12) := box26864_8_gram14_rightRows.map Grid.ofRows
private theorem box26864_8_gram14_right_eq : splitChild? row26864Orientation.signs box26864_8_gram14_run0 0 0 1 7 (-10331365385451) true = box26864_8_gram14_right := by decide +kernel

private def box26864_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram14_left.bind (run row26864Orientation.signs 14 0xa072a04242a0a2404297748192a0907287a192a17081a971a2712180))).map Grid.toRows)
private def box26864_8_gram15_run0 : Option (Grid 12) := box26864_8_gram15_run0Rows.map Grid.ofRows
private theorem box26864_8_gram15_run0_eq : (box26864_8_gram14_left.bind (run row26864Orientation.signs 14 0xa072a04242a0a2404297748192a0907287a192a17081a971a2712180)) = box26864_8_gram15_run0 := by decide +kernel

private theorem box26864_8_gram15_run : box26864_8_gram14_left.bind (run row26864Orientation.signs 14 0xa072a04242a0a2404297748192a0907287a192a17081a971a2712180) = box26864_8_gram15_run0 :=
  box26864_8_gram15_run0_eq

def box26864_8_gram15 : Tree 12 := .close 14 0xa072a04242a0a2404297748192a0907287a192a17081a971a2712180
private theorem box26864_8_gram15_checked : box26864_8_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box26864_8_gram15_run (by decide +kernel)

private def box26864_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram14_right.bind (run row26864Orientation.signs 32 0x82b6b296b986b2938692b962927182719341328021809140b2a8b2968296b986a27192719841904192a082a08690a180984091409184ba53a0729072607292a190817081a971a271a980a38091802180984098a49174907287a192a174817081a971a271903182a0a180218082a79174a07287a174817081a27182712180))).map Grid.toRows)
private def box26864_8_gram16_run0 : Option (Grid 12) := box26864_8_gram16_run0Rows.map Grid.ofRows
private theorem box26864_8_gram16_run0_eq : (box26864_8_gram14_right.bind (run row26864Orientation.signs 32 0x82b6b296b986b2938692b962927182719341328021809140b2a8b2968296b986a27192719841904192a082a08690a180984091409184ba53a0729072607292a190817081a971a271a980a38091802180984098a49174907287a192a174817081a971a271903182a0a180218082a79174a07287a174817081a27182712180)) = box26864_8_gram16_run0 := by decide +kernel

private def box26864_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram16_run0.bind (run row26864Orientation.signs 31 0x82b6b296b986b2938692b962927182719341328021809140b2a8b2968296b986a27192719841904192a082a08690a180984091409184ba53a07290726072))).map Grid.toRows)
private def box26864_8_gram16_run32 : Option (Grid 12) := box26864_8_gram16_run32Rows.map Grid.ofRows
private theorem box26864_8_gram16_run32_eq : (box26864_8_gram16_run0.bind (run row26864Orientation.signs 31 0x82b6b296b986b2938692b962927182719341328021809140b2a8b2968296b986a27192719841904192a082a08690a180984091409184ba53a07290726072)) = box26864_8_gram16_run32 := by decide +kernel

private theorem box26864_8_gram16_run : box26864_8_gram14_right.bind (run row26864Orientation.signs 63 0x82b6b296b986b2938692b962927182719341328021809140b2a8b2968296b986a27192719841904192a082a08690a180984091409184ba53a0729072607292a190817081a971a271a980a38091802180984098a49174907287a192a174817081a971a271903182a0a180218082a79174a07287a174817081a27182712180) = box26864_8_gram16_run32 :=
  run_from_eq row26864Orientation.signs 32 31 0x82b6b296b986b2938692b962927182719341328021809140b2a8b2968296b986a27192719841904192a082a08690a180984091409184ba53a0729072607292a190817081a971a271a980a38091802180984098a49174907287a192a174817081a971a271903182a0a180218082a79174a07287a174817081a27182712180 box26864_8_gram16_run0_eq (box26864_8_gram16_run32_eq)

def box26864_8_gram16 : Tree 12 := .close 63 0x82b6b296b986b2938692b962927182719341328021809140b2a8b2968296b986a27192719841904192a082a08690a180984091409184ba53a0729072607292a190817081a971a271a980a38091802180984098a49174907287a192a174817081a971a271903182a0a180218082a79174a07287a174817081a27182712180
private theorem box26864_8_gram16_checked : box26864_8_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box26864_8_gram16_run (by decide +kernel)

def box26864_8_gram14 : Tree 12 := .split 9 0x82a0a2712180a287827182a0a48087a1a081 1 7 (-10331365385451) box26864_8_gram15 box26864_8_gram16
private theorem box26864_8_gram14_checked : box26864_8_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box26864_8_gram14_run box26864_8_gram14_left_eq box26864_8_gram14_right_eq box26864_8_gram15_checked box26864_8_gram16_checked

private def box26864_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram13_right.bind (run row26864Orientation.signs 29 0xb296b962b981b281928182719180218098409174907282b1b2818271923182a021808270874082a7b1a591a470a287a174a1ba81a081a1803210))).map Grid.toRows)
private def box26864_8_gram17_run0 : Option (Grid 12) := box26864_8_gram17_run0Rows.map Grid.ofRows
private theorem box26864_8_gram17_run0_eq : (box26864_8_gram13_right.bind (run row26864Orientation.signs 29 0xb296b962b981b281928182719180218098409174907282b1b2818271923182a021808270874082a7b1a591a470a287a174a1ba81a081a1803210)) = box26864_8_gram17_run0 := by decide +kernel

private theorem box26864_8_gram17_run : box26864_8_gram13_right.bind (run row26864Orientation.signs 29 0xb296b962b981b281928182719180218098409174907282b1b2818271923182a021808270874082a7b1a591a470a287a174a1ba81a081a1803210) = box26864_8_gram17_run0 :=
  box26864_8_gram17_run0_eq

def box26864_8_gram17 : Tree 12 := .close 29 0xb296b962b981b281928182719180218098409174907282b1b2818271923182a021808270874082a7b1a591a470a287a174a1ba81a081a1803210
private theorem box26864_8_gram17_checked : box26864_8_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box26864_8_gram17_run (by decide +kernel)

def box26864_8_gram13 : Tree 12 := .split 11 0xa07270812180874082a0a07270818740917474817081 1 10 (81992526699170) box26864_8_gram14 box26864_8_gram17
private theorem box26864_8_gram13_checked : box26864_8_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box26864_8_gram13_run box26864_8_gram13_left_eq box26864_8_gram13_right_eq box26864_8_gram14_checked box26864_8_gram17_checked

private def box26864_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_8_gram12_right.bind (run row26864Orientation.signs 32 0x82968692928198419180218098408620821021a79174907292a17481a2719031a18071802180827082a7a9749174a072607287a17481a2817081a97182718741))).map Grid.toRows)
private def box26864_8_gram18_run0 : Option (Grid 12) := box26864_8_gram18_run0Rows.map Grid.ofRows
private theorem box26864_8_gram18_run0_eq : (box26864_8_gram12_right.bind (run row26864Orientation.signs 32 0x82968692928198419180218098408620821021a79174907292a17481a2719031a18071802180827082a7a9749174a072607287a17481a2817081a97182718741)) = box26864_8_gram18_run0 := by decide +kernel

private theorem box26864_8_gram18_run : box26864_8_gram12_right.bind (run row26864Orientation.signs 32 0x82968692928198419180218098408620821021a79174907292a17481a2719031a18071802180827082a7a9749174a072607287a17481a2817081a97182718741) = box26864_8_gram18_run0 :=
  box26864_8_gram18_run0_eq

def box26864_8_gram18 : Tree 12 := .close 32 0x82968692928198419180218098408620821021a79174907292a17481a2719031a18071802180827082a7a9749174a072607287a17481a2817081a97182718741
private theorem box26864_8_gram18_checked : box26864_8_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box26864_8_gram18_run (by decide +kernel)

def box26864_8_gram12 : Tree 12 := .split 2 0x71a44210 1 7 (21150503768111) box26864_8_gram13 box26864_8_gram18
private theorem box26864_8_gram12_checked : box26864_8_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_8_gram12_run box26864_8_gram12_left_eq box26864_8_gram12_right_eq box26864_8_gram13_checked box26864_8_gram18_checked

def box26864_8_gram0 : Tree 12 := .split 8 0x82302130321090438043a08180412130 1 7 (-41813234539012) box26864_8_gram1 box26864_8_gram12
private theorem box26864_8_gram0_checked : box26864_8_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_8_start = true :=
  Tree.checkToFrom_split_eq box26864_8_gram0_run box26864_8_gram0_left_eq box26864_8_gram0_right_eq box26864_8_gram1_checked box26864_8_gram12_checked

def box26864_8 : CoherenceTree 12 := .box box26864_8_gram0

theorem box26864_8_checked : box26864_8.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box26864_8_gram0)
    box26864_8_start_eq box26864_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
