module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram379_right.bind (run row12112Orientation.signs 13 0x3210213042103210213032102130321021303210213032102130))).map Grid.toRows)
private def box12112_24_gram581_run0 : Option (Grid 12) := box12112_24_gram581_run0Rows.map Grid.ofRows
private theorem box12112_24_gram581_run0_eq : (box12112_24_gram379_right.bind (run row12112Orientation.signs 13 0x3210213042103210213032102130321021303210213032102130)) = box12112_24_gram581_run0 := by decide +kernel

private theorem box12112_24_gram581_run : box12112_24_gram379_right.bind (run row12112Orientation.signs 13 0x3210213042103210213032102130321021303210213032102130) = box12112_24_gram581_run0 :=
  box12112_24_gram581_run0_eq

private def box12112_24_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram581_run0 0 0 3 6 (-27972268538019) false).map Grid.toRows)
private def box12112_24_gram581_left : Option (Grid 12) := box12112_24_gram581_leftRows.map Grid.ofRows
private theorem box12112_24_gram581_left_eq : splitChild? row12112Orientation.signs box12112_24_gram581_run0 0 0 3 6 (-27972268538019) false = box12112_24_gram581_left := by decide +kernel

private def box12112_24_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram581_run0 0 0 3 6 (-27972268538019) true).map Grid.toRows)
private def box12112_24_gram581_right : Option (Grid 12) := box12112_24_gram581_rightRows.map Grid.ofRows
private theorem box12112_24_gram581_right_eq : splitChild? row12112Orientation.signs box12112_24_gram581_run0 0 0 3 6 (-27972268538019) true = box12112_24_gram581_right := by decide +kernel

private theorem box12112_24_gram582_run : box12112_24_gram581_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram581_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram581_left

private def box12112_24_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram581_left 0 0 2 8 (-72042579107137) false).map Grid.toRows)
private def box12112_24_gram582_left : Option (Grid 12) := box12112_24_gram582_leftRows.map Grid.ofRows
private theorem box12112_24_gram582_left_eq : splitChild? row12112Orientation.signs box12112_24_gram581_left 0 0 2 8 (-72042579107137) false = box12112_24_gram582_left := by decide +kernel

private def box12112_24_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram581_left 0 0 2 8 (-72042579107137) true).map Grid.toRows)
private def box12112_24_gram582_right : Option (Grid 12) := box12112_24_gram582_rightRows.map Grid.ofRows
private theorem box12112_24_gram582_right_eq : splitChild? row12112Orientation.signs box12112_24_gram581_left 0 0 2 8 (-72042579107137) true = box12112_24_gram582_right := by decide +kernel

private def box12112_24_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram582_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_24_gram583_run0 : Option (Grid 12) := box12112_24_gram583_run0Rows.map Grid.ofRows
private theorem box12112_24_gram583_run0_eq : (box12112_24_gram582_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_24_gram583_run0 := by decide +kernel

private theorem box12112_24_gram583_run : box12112_24_gram582_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_24_gram583_run0 :=
  box12112_24_gram583_run0_eq

private def box12112_24_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram583_run0 0 0 3 6 (-51589809515270) false).map Grid.toRows)
private def box12112_24_gram583_left : Option (Grid 12) := box12112_24_gram583_leftRows.map Grid.ofRows
private theorem box12112_24_gram583_left_eq : splitChild? row12112Orientation.signs box12112_24_gram583_run0 0 0 3 6 (-51589809515270) false = box12112_24_gram583_left := by decide +kernel

private def box12112_24_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram583_run0 0 0 3 6 (-51589809515270) true).map Grid.toRows)
private def box12112_24_gram583_right : Option (Grid 12) := box12112_24_gram583_rightRows.map Grid.ofRows
private theorem box12112_24_gram583_right_eq : splitChild? row12112Orientation.signs box12112_24_gram583_run0 0 0 3 6 (-51589809515270) true = box12112_24_gram583_right := by decide +kernel

private def box12112_24_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram583_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_24_gram584_run0 : Option (Grid 12) := box12112_24_gram584_run0Rows.map Grid.ofRows
private theorem box12112_24_gram584_run0_eq : (box12112_24_gram583_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_24_gram584_run0 := by decide +kernel

private theorem box12112_24_gram584_run : box12112_24_gram583_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_24_gram584_run0 :=
  box12112_24_gram584_run0_eq

def box12112_24_gram584 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_24_gram584_checked : box12112_24_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram583_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram584_run (by decide +kernel)

private def box12112_24_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram583_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_24_gram585_run0 : Option (Grid 12) := box12112_24_gram585_run0Rows.map Grid.ofRows
private theorem box12112_24_gram585_run0_eq : (box12112_24_gram583_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_24_gram585_run0 := by decide +kernel

private theorem box12112_24_gram585_run : box12112_24_gram583_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_24_gram585_run0 :=
  box12112_24_gram585_run0_eq

private def box12112_24_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram585_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram585_left : Option (Grid 12) := box12112_24_gram585_leftRows.map Grid.ofRows
private theorem box12112_24_gram585_left_eq : splitChild? row12112Orientation.signs box12112_24_gram585_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram585_left := by decide +kernel

private def box12112_24_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram585_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram585_right : Option (Grid 12) := box12112_24_gram585_rightRows.map Grid.ofRows
private theorem box12112_24_gram585_right_eq : splitChild? row12112Orientation.signs box12112_24_gram585_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram585_right := by decide +kernel

private def box12112_24_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram585_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_24_gram586_run0 : Option (Grid 12) := box12112_24_gram586_run0Rows.map Grid.ofRows
private theorem box12112_24_gram586_run0_eq : (box12112_24_gram585_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_24_gram586_run0 := by decide +kernel

private theorem box12112_24_gram586_run : box12112_24_gram585_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_24_gram586_run0 :=
  box12112_24_gram586_run0_eq

def box12112_24_gram586 : Tree 12 := .close 2 0x82968632
private theorem box12112_24_gram586_checked : box12112_24_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram585_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram586_run (by decide +kernel)

private def box12112_24_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram585_right.bind (run row12112Orientation.signs 18 0x829686328296863292718296718391828132927191838173936271329271928672838132))).map Grid.toRows)
private def box12112_24_gram587_run0 : Option (Grid 12) := box12112_24_gram587_run0Rows.map Grid.ofRows
private theorem box12112_24_gram587_run0_eq : (box12112_24_gram585_right.bind (run row12112Orientation.signs 18 0x829686328296863292718296718391828132927191838173936271329271928672838132)) = box12112_24_gram587_run0 := by decide +kernel

private theorem box12112_24_gram587_run : box12112_24_gram585_right.bind (run row12112Orientation.signs 18 0x829686328296863292718296718391828132927191838173936271329271928672838132) = box12112_24_gram587_run0 :=
  box12112_24_gram587_run0_eq

def box12112_24_gram587 : Tree 12 := .close 18 0x829686328296863292718296718391828132927191838173936271329271928672838132
private theorem box12112_24_gram587_checked : box12112_24_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram585_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram587_run (by decide +kernel)

def box12112_24_gram585 : Tree 12 := .split 2 0x86737263 2 8 (-94769787918477) box12112_24_gram586 box12112_24_gram587
private theorem box12112_24_gram585_checked : box12112_24_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram583_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram585_run box12112_24_gram585_left_eq box12112_24_gram585_right_eq box12112_24_gram586_checked box12112_24_gram587_checked

def box12112_24_gram583 : Tree 12 := .split 3 0x927172838632 3 6 (-51589809515270) box12112_24_gram584 box12112_24_gram585
private theorem box12112_24_gram583_checked : box12112_24_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram582_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram583_run box12112_24_gram583_left_eq box12112_24_gram583_right_eq box12112_24_gram584_checked box12112_24_gram585_checked

private def box12112_24_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram582_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_24_gram588_run0 : Option (Grid 12) := box12112_24_gram588_run0Rows.map Grid.ofRows
private theorem box12112_24_gram588_run0_eq : (box12112_24_gram582_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_24_gram588_run0 := by decide +kernel

private theorem box12112_24_gram588_run : box12112_24_gram582_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_24_gram588_run0 :=
  box12112_24_gram588_run0_eq

def box12112_24_gram588 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_24_gram588_checked : box12112_24_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram582_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram588_run (by decide +kernel)

def box12112_24_gram582 : Tree 12 := .split 0 0x0 2 8 (-72042579107137) box12112_24_gram583 box12112_24_gram588
private theorem box12112_24_gram582_checked : box12112_24_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram581_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram582_run box12112_24_gram582_left_eq box12112_24_gram582_right_eq box12112_24_gram583_checked box12112_24_gram588_checked

private def box12112_24_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram581_right.bind (run row12112Orientation.signs 7 0x4251513250325120506365326032))).map Grid.toRows)
private def box12112_24_gram589_run0 : Option (Grid 12) := box12112_24_gram589_run0Rows.map Grid.ofRows
private theorem box12112_24_gram589_run0_eq : (box12112_24_gram581_right.bind (run row12112Orientation.signs 7 0x4251513250325120506365326032)) = box12112_24_gram589_run0 := by decide +kernel

private theorem box12112_24_gram589_run : box12112_24_gram581_right.bind (run row12112Orientation.signs 7 0x4251513250325120506365326032) = box12112_24_gram589_run0 :=
  box12112_24_gram589_run0_eq

private def box12112_24_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram589_run0 0 0 2 8 (-72042579107137) false).map Grid.toRows)
private def box12112_24_gram589_left : Option (Grid 12) := box12112_24_gram589_leftRows.map Grid.ofRows
private theorem box12112_24_gram589_left_eq : splitChild? row12112Orientation.signs box12112_24_gram589_run0 0 0 2 8 (-72042579107137) false = box12112_24_gram589_left := by decide +kernel

private def box12112_24_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram589_run0 0 0 2 8 (-72042579107137) true).map Grid.toRows)
private def box12112_24_gram589_right : Option (Grid 12) := box12112_24_gram589_rightRows.map Grid.ofRows
private theorem box12112_24_gram589_right_eq : splitChild? row12112Orientation.signs box12112_24_gram589_run0 0 0 2 8 (-72042579107137) true = box12112_24_gram589_right := by decide +kernel

private def box12112_24_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram589_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_24_gram590_run0 : Option (Grid 12) := box12112_24_gram590_run0Rows.map Grid.ofRows
private theorem box12112_24_gram590_run0_eq : (box12112_24_gram589_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_24_gram590_run0 := by decide +kernel

private theorem box12112_24_gram590_run : box12112_24_gram589_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_24_gram590_run0 :=
  box12112_24_gram590_run0_eq

private def box12112_24_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram590_run0 0 0 3 6 (-4354727560768) false).map Grid.toRows)
private def box12112_24_gram590_left : Option (Grid 12) := box12112_24_gram590_leftRows.map Grid.ofRows
private theorem box12112_24_gram590_left_eq : splitChild? row12112Orientation.signs box12112_24_gram590_run0 0 0 3 6 (-4354727560768) false = box12112_24_gram590_left := by decide +kernel

private def box12112_24_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram590_run0 0 0 3 6 (-4354727560768) true).map Grid.toRows)
private def box12112_24_gram590_right : Option (Grid 12) := box12112_24_gram590_rightRows.map Grid.ofRows
private theorem box12112_24_gram590_right_eq : splitChild? row12112Orientation.signs box12112_24_gram590_run0 0 0 3 6 (-4354727560768) true = box12112_24_gram590_right := by decide +kernel

private def box12112_24_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram590_left.bind (run row12112Orientation.signs 3 0x867372638632))).map Grid.toRows)
private def box12112_24_gram591_run0 : Option (Grid 12) := box12112_24_gram591_run0Rows.map Grid.ofRows
private theorem box12112_24_gram591_run0_eq : (box12112_24_gram590_left.bind (run row12112Orientation.signs 3 0x867372638632)) = box12112_24_gram591_run0 := by decide +kernel

private theorem box12112_24_gram591_run : box12112_24_gram590_left.bind (run row12112Orientation.signs 3 0x867372638632) = box12112_24_gram591_run0 :=
  box12112_24_gram591_run0_eq

private def box12112_24_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram591_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram591_left : Option (Grid 12) := box12112_24_gram591_leftRows.map Grid.ofRows
private theorem box12112_24_gram591_left_eq : splitChild? row12112Orientation.signs box12112_24_gram591_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram591_left := by decide +kernel

private def box12112_24_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram591_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram591_right : Option (Grid 12) := box12112_24_gram591_rightRows.map Grid.ofRows
private theorem box12112_24_gram591_right_eq : splitChild? row12112Orientation.signs box12112_24_gram591_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram591_right := by decide +kernel

private def box12112_24_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram591_left.bind (run row12112Orientation.signs 5 0x82969271928672838632))).map Grid.toRows)
private def box12112_24_gram592_run0 : Option (Grid 12) := box12112_24_gram592_run0Rows.map Grid.ofRows
private theorem box12112_24_gram592_run0_eq : (box12112_24_gram591_left.bind (run row12112Orientation.signs 5 0x82969271928672838632)) = box12112_24_gram592_run0 := by decide +kernel

private theorem box12112_24_gram592_run : box12112_24_gram591_left.bind (run row12112Orientation.signs 5 0x82969271928672838632) = box12112_24_gram592_run0 :=
  box12112_24_gram592_run0_eq

def box12112_24_gram592 : Tree 12 := .close 5 0x82969271928672838632
private theorem box12112_24_gram592_checked : box12112_24_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram591_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram592_run (by decide +kernel)

private def box12112_24_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram591_right.bind (run row12112Orientation.signs 2 0x92718132))).map Grid.toRows)
private def box12112_24_gram593_run0 : Option (Grid 12) := box12112_24_gram593_run0Rows.map Grid.ofRows
private theorem box12112_24_gram593_run0_eq : (box12112_24_gram591_right.bind (run row12112Orientation.signs 2 0x92718132)) = box12112_24_gram593_run0 := by decide +kernel

private theorem box12112_24_gram593_run : box12112_24_gram591_right.bind (run row12112Orientation.signs 2 0x92718132) = box12112_24_gram593_run0 :=
  box12112_24_gram593_run0_eq

private def box12112_24_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram593_run0 0 0 3 6 (-16163498049394) false).map Grid.toRows)
private def box12112_24_gram593_left : Option (Grid 12) := box12112_24_gram593_leftRows.map Grid.ofRows
private theorem box12112_24_gram593_left_eq : splitChild? row12112Orientation.signs box12112_24_gram593_run0 0 0 3 6 (-16163498049394) false = box12112_24_gram593_left := by decide +kernel

private def box12112_24_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram593_run0 0 0 3 6 (-16163498049394) true).map Grid.toRows)
private def box12112_24_gram593_right : Option (Grid 12) := box12112_24_gram593_rightRows.map Grid.ofRows
private theorem box12112_24_gram593_right_eq : splitChild? row12112Orientation.signs box12112_24_gram593_run0 0 0 3 6 (-16163498049394) true = box12112_24_gram593_right := by decide +kernel

private def box12112_24_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram593_left.bind (run row12112Orientation.signs 21 0x956292717183918281328673817376327132703292867283918386737263936286326532613260326130))).map Grid.toRows)
private def box12112_24_gram594_run0 : Option (Grid 12) := box12112_24_gram594_run0Rows.map Grid.ofRows
private theorem box12112_24_gram594_run0_eq : (box12112_24_gram593_left.bind (run row12112Orientation.signs 21 0x956292717183918281328673817376327132703292867283918386737263936286326532613260326130)) = box12112_24_gram594_run0 := by decide +kernel

private theorem box12112_24_gram594_run : box12112_24_gram593_left.bind (run row12112Orientation.signs 21 0x956292717183918281328673817376327132703292867283918386737263936286326532613260326130) = box12112_24_gram594_run0 :=
  box12112_24_gram594_run0_eq

private def box12112_24_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram594_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram594_left : Option (Grid 12) := box12112_24_gram594_leftRows.map Grid.ofRows
private theorem box12112_24_gram594_left_eq : splitChild? row12112Orientation.signs box12112_24_gram594_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram594_left := by decide +kernel

private def box12112_24_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram594_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram594_right : Option (Grid 12) := box12112_24_gram594_rightRows.map Grid.ofRows
private theorem box12112_24_gram594_right_eq : splitChild? row12112Orientation.signs box12112_24_gram594_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram594_right := by decide +kernel

private def box12112_24_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram594_left.bind (run row12112Orientation.signs 14 0x92869285869295829562863292718296928672837183918286328132))).map Grid.toRows)
private def box12112_24_gram595_run0 : Option (Grid 12) := box12112_24_gram595_run0Rows.map Grid.ofRows
private theorem box12112_24_gram595_run0_eq : (box12112_24_gram594_left.bind (run row12112Orientation.signs 14 0x92869285869295829562863292718296928672837183918286328132)) = box12112_24_gram595_run0 := by decide +kernel

private theorem box12112_24_gram595_run : box12112_24_gram594_left.bind (run row12112Orientation.signs 14 0x92869285869295829562863292718296928672837183918286328132) = box12112_24_gram595_run0 :=
  box12112_24_gram595_run0_eq

def box12112_24_gram595 : Tree 12 := .close 14 0x92869285869295829562863292718296928672837183918286328132
private theorem box12112_24_gram595_checked : box12112_24_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram594_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram595_run (by decide +kernel)

private def box12112_24_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram594_right.bind (run row12112Orientation.signs 28 0x8641843143218690431061988196908680638692918290829052927190714251902140216198549692864285718365829182518286328132))).map Grid.toRows)
private def box12112_24_gram596_run0 : Option (Grid 12) := box12112_24_gram596_run0Rows.map Grid.ofRows
private theorem box12112_24_gram596_run0_eq : (box12112_24_gram594_right.bind (run row12112Orientation.signs 28 0x8641843143218690431061988196908680638692918290829052927190714251902140216198549692864285718365829182518286328132)) = box12112_24_gram596_run0 := by decide +kernel

private theorem box12112_24_gram596_run : box12112_24_gram594_right.bind (run row12112Orientation.signs 28 0x8641843143218690431061988196908680638692918290829052927190714251902140216198549692864285718365829182518286328132) = box12112_24_gram596_run0 :=
  box12112_24_gram596_run0_eq

def box12112_24_gram596 : Tree 12 := .close 28 0x8641843143218690431061988196908680638692918290829052927190714251902140216198549692864285718365829182518286328132
private theorem box12112_24_gram596_checked : box12112_24_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram594_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram596_run (by decide +kernel)

def box12112_24_gram594 : Tree 12 := .split 21 0x956292717183918281328673817376327132703292867283918386737263936286326532613260326130 2 8 (-83406183512807) box12112_24_gram595 box12112_24_gram596
private theorem box12112_24_gram594_checked : box12112_24_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram593_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram594_run box12112_24_gram594_left_eq box12112_24_gram594_right_eq box12112_24_gram595_checked box12112_24_gram596_checked

private def box12112_24_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram593_right.bind (run row12112Orientation.signs 15 0x906393629271907191839362927191837063936290216130768365326032))).map Grid.toRows)
private def box12112_24_gram597_run0 : Option (Grid 12) := box12112_24_gram597_run0Rows.map Grid.ofRows
private theorem box12112_24_gram597_run0_eq : (box12112_24_gram593_right.bind (run row12112Orientation.signs 15 0x906393629271907191839362927191837063936290216130768365326032)) = box12112_24_gram597_run0 := by decide +kernel

private theorem box12112_24_gram597_run : box12112_24_gram593_right.bind (run row12112Orientation.signs 15 0x906393629271907191839362927191837063936290216130768365326032) = box12112_24_gram597_run0 :=
  box12112_24_gram597_run0_eq

private def box12112_24_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram597_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram597_left : Option (Grid 12) := box12112_24_gram597_leftRows.map Grid.ofRows
private theorem box12112_24_gram597_left_eq : splitChild? row12112Orientation.signs box12112_24_gram597_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram597_left := by decide +kernel

private def box12112_24_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram597_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram597_right : Option (Grid 12) := box12112_24_gram597_rightRows.map Grid.ofRows
private theorem box12112_24_gram597_right_eq : splitChild? row12112Orientation.signs box12112_24_gram597_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram597_right := by decide +kernel

private def box12112_24_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram597_left.bind (run row12112Orientation.signs 32 0x619464838491439186906130609880969086918290829052869092869063806395829382936286328132927190718690928691838673817390639362763271327032927192867283918386328132))).map Grid.toRows)
private def box12112_24_gram598_run0 : Option (Grid 12) := box12112_24_gram598_run0Rows.map Grid.ofRows
private theorem box12112_24_gram598_run0_eq : (box12112_24_gram597_left.bind (run row12112Orientation.signs 32 0x619464838491439186906130609880969086918290829052869092869063806395829382936286328132927190718690928691838673817390639362763271327032927192867283918386328132)) = box12112_24_gram598_run0 := by decide +kernel

private def box12112_24_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram598_run0.bind (run row12112Orientation.signs 7 0x6194648384914391869061306098))).map Grid.toRows)
private def box12112_24_gram598_run32 : Option (Grid 12) := box12112_24_gram598_run32Rows.map Grid.ofRows
private theorem box12112_24_gram598_run32_eq : (box12112_24_gram598_run0.bind (run row12112Orientation.signs 7 0x6194648384914391869061306098)) = box12112_24_gram598_run32 := by decide +kernel

private theorem box12112_24_gram598_run : box12112_24_gram597_left.bind (run row12112Orientation.signs 39 0x619464838491439186906130609880969086918290829052869092869063806395829382936286328132927190718690928691838673817390639362763271327032927192867283918386328132) = box12112_24_gram598_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x619464838491439186906130609880969086918290829052869092869063806395829382936286328132927190718690928691838673817390639362763271327032927192867283918386328132 box12112_24_gram598_run0_eq (box12112_24_gram598_run32_eq)

def box12112_24_gram598 : Tree 12 := .close 39 0x619464838491439186906130609880969086918290829052869092869063806395829382936286328132927190718690928691838673817390639362763271327032927192867283918386328132
private theorem box12112_24_gram598_checked : box12112_24_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram597_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram598_run (by decide +kernel)

private def box12112_24_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram597_right.bind (run row12112Orientation.signs 11 0x61946483845343214310863240218690428586528032))).map Grid.toRows)
private def box12112_24_gram599_run0 : Option (Grid 12) := box12112_24_gram599_run0Rows.map Grid.ofRows
private theorem box12112_24_gram599_run0_eq : (box12112_24_gram597_right.bind (run row12112Orientation.signs 11 0x61946483845343214310863240218690428586528032)) = box12112_24_gram599_run0 := by decide +kernel

private theorem box12112_24_gram599_run : box12112_24_gram597_right.bind (run row12112Orientation.signs 11 0x61946483845343214310863240218690428586528032) = box12112_24_gram599_run0 :=
  box12112_24_gram599_run0_eq

def box12112_24_gram599 : Tree 12 := .close 11 0x61946483845343214310863240218690428586528032
private theorem box12112_24_gram599_checked : box12112_24_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram597_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram599_run (by decide +kernel)

def box12112_24_gram597 : Tree 12 := .split 15 0x906393629271907191839362927191837063936290216130768365326032 2 8 (-83406183512807) box12112_24_gram598 box12112_24_gram599
private theorem box12112_24_gram597_checked : box12112_24_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram593_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram597_run box12112_24_gram597_left_eq box12112_24_gram597_right_eq box12112_24_gram598_checked box12112_24_gram599_checked

def box12112_24_gram593 : Tree 12 := .split 2 0x92718132 3 6 (-16163498049394) box12112_24_gram594 box12112_24_gram597
private theorem box12112_24_gram593_checked : box12112_24_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram591_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram593_run box12112_24_gram593_left_eq box12112_24_gram593_right_eq box12112_24_gram594_checked box12112_24_gram597_checked

def box12112_24_gram591 : Tree 12 := .split 3 0x867372638632 2 8 (-94769787918477) box12112_24_gram592 box12112_24_gram593
private theorem box12112_24_gram591_checked : box12112_24_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram590_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram591_run box12112_24_gram591_left_eq box12112_24_gram591_right_eq box12112_24_gram592_checked box12112_24_gram593_checked

private def box12112_24_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram590_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_24_gram600_run0 : Option (Grid 12) := box12112_24_gram600_run0Rows.map Grid.ofRows
private theorem box12112_24_gram600_run0_eq : (box12112_24_gram590_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_24_gram600_run0 := by decide +kernel

private theorem box12112_24_gram600_run : box12112_24_gram590_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_24_gram600_run0 :=
  box12112_24_gram600_run0_eq

private def box12112_24_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram600_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram600_left : Option (Grid 12) := box12112_24_gram600_leftRows.map Grid.ofRows
private theorem box12112_24_gram600_left_eq : splitChild? row12112Orientation.signs box12112_24_gram600_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram600_left := by decide +kernel

private def box12112_24_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram600_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram600_right : Option (Grid 12) := box12112_24_gram600_rightRows.map Grid.ofRows
private theorem box12112_24_gram600_right_eq : splitChild? row12112Orientation.signs box12112_24_gram600_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram600_right := by decide +kernel

private def box12112_24_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram600_left.bind (run row12112Orientation.signs 9 0x927190319183936276329271728386328132))).map Grid.toRows)
private def box12112_24_gram601_run0 : Option (Grid 12) := box12112_24_gram601_run0Rows.map Grid.ofRows
private theorem box12112_24_gram601_run0_eq : (box12112_24_gram600_left.bind (run row12112Orientation.signs 9 0x927190319183936276329271728386328132)) = box12112_24_gram601_run0 := by decide +kernel

private theorem box12112_24_gram601_run : box12112_24_gram600_left.bind (run row12112Orientation.signs 9 0x927190319183936276329271728386328132) = box12112_24_gram601_run0 :=
  box12112_24_gram601_run0_eq

private def box12112_24_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram601_run0 0 0 3 6 (7454042927857) false).map Grid.toRows)
private def box12112_24_gram601_left : Option (Grid 12) := box12112_24_gram601_leftRows.map Grid.ofRows
private theorem box12112_24_gram601_left_eq : splitChild? row12112Orientation.signs box12112_24_gram601_run0 0 0 3 6 (7454042927857) false = box12112_24_gram601_left := by decide +kernel

private def box12112_24_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram601_run0 0 0 3 6 (7454042927857) true).map Grid.toRows)
private def box12112_24_gram601_right : Option (Grid 12) := box12112_24_gram601_rightRows.map Grid.ofRows
private theorem box12112_24_gram601_right_eq : splitChild? row12112Orientation.signs box12112_24_gram601_run0 0 0 3 6 (7454042927857) true = box12112_24_gram601_right := by decide +kernel

private def box12112_24_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram601_left.bind (run row12112Orientation.signs 6 0x829692868632829686738632))).map Grid.toRows)
private def box12112_24_gram602_run0 : Option (Grid 12) := box12112_24_gram602_run0Rows.map Grid.ofRows
private theorem box12112_24_gram602_run0_eq : (box12112_24_gram601_left.bind (run row12112Orientation.signs 6 0x829692868632829686738632)) = box12112_24_gram602_run0 := by decide +kernel

private theorem box12112_24_gram602_run : box12112_24_gram601_left.bind (run row12112Orientation.signs 6 0x829692868632829686738632) = box12112_24_gram602_run0 :=
  box12112_24_gram602_run0_eq

def box12112_24_gram602 : Tree 12 := .close 6 0x829692868632829686738632
private theorem box12112_24_gram602_checked : box12112_24_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram601_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram602_run (by decide +kernel)

private def box12112_24_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram601_right.bind (run row12112Orientation.signs 32 0x8196619464839183816393628491927143218690421092869183718381638063936290524391927190714031869092869183906380639582956293624391927190718690928691839063936290718690928691839063936286909286907186909063706393629271907176839183867370639362613260326130))).map Grid.toRows)
private def box12112_24_gram603_run0 : Option (Grid 12) := box12112_24_gram603_run0Rows.map Grid.ofRows
private theorem box12112_24_gram603_run0_eq : (box12112_24_gram601_right.bind (run row12112Orientation.signs 32 0x8196619464839183816393628491927143218690421092869183718381638063936290524391927190714031869092869183906380639582956293624391927190718690928691839063936290718690928691839063936286909286907186909063706393629271907176839183867370639362613260326130)) = box12112_24_gram603_run0 := by decide +kernel

private def box12112_24_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram603_run0.bind (run row12112Orientation.signs 29 0x81966194648391838163936284919271432186904210928691837183816380639362905243919271907140318690928691839063806395829562))).map Grid.toRows)
private def box12112_24_gram603_run32 : Option (Grid 12) := box12112_24_gram603_run32Rows.map Grid.ofRows
private theorem box12112_24_gram603_run32_eq : (box12112_24_gram603_run0.bind (run row12112Orientation.signs 29 0x81966194648391838163936284919271432186904210928691837183816380639362905243919271907140318690928691839063806395829562)) = box12112_24_gram603_run32 := by decide +kernel

private theorem box12112_24_gram603_run : box12112_24_gram601_right.bind (run row12112Orientation.signs 61 0x8196619464839183816393628491927143218690421092869183718381638063936290524391927190714031869092869183906380639582956293624391927190718690928691839063936290718690928691839063936286909286907186909063706393629271907176839183867370639362613260326130) = box12112_24_gram603_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0x8196619464839183816393628491927143218690421092869183718381638063936290524391927190714031869092869183906380639582956293624391927190718690928691839063936290718690928691839063936286909286907186909063706393629271907176839183867370639362613260326130 box12112_24_gram603_run0_eq (box12112_24_gram603_run32_eq)

def box12112_24_gram603 : Tree 12 := .close 61 0x8196619464839183816393628491927143218690421092869183718381638063936290524391927190714031869092869183906380639582956293624391927190718690928691839063936290718690928691839063936286909286907186909063706393629271907176839183867370639362613260326130
private theorem box12112_24_gram603_checked : box12112_24_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram601_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram603_run (by decide +kernel)

def box12112_24_gram601 : Tree 12 := .split 9 0x927190319183936276329271728386328132 3 6 (7454042927857) box12112_24_gram602 box12112_24_gram603
private theorem box12112_24_gram601_checked : box12112_24_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram600_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram601_run box12112_24_gram601_left_eq box12112_24_gram601_right_eq box12112_24_gram602_checked box12112_24_gram603_checked

private def box12112_24_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram600_right.bind (run row12112Orientation.signs 3 0x927142858132))).map Grid.toRows)
private def box12112_24_gram604_run0 : Option (Grid 12) := box12112_24_gram604_run0Rows.map Grid.ofRows
private theorem box12112_24_gram604_run0_eq : (box12112_24_gram600_right.bind (run row12112Orientation.signs 3 0x927142858132)) = box12112_24_gram604_run0 := by decide +kernel

private theorem box12112_24_gram604_run : box12112_24_gram600_right.bind (run row12112Orientation.signs 3 0x927142858132) = box12112_24_gram604_run0 :=
  box12112_24_gram604_run0_eq

private def box12112_24_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram604_run0 0 0 3 6 (7454042927857) false).map Grid.toRows)
private def box12112_24_gram604_left : Option (Grid 12) := box12112_24_gram604_leftRows.map Grid.ofRows
private theorem box12112_24_gram604_left_eq : splitChild? row12112Orientation.signs box12112_24_gram604_run0 0 0 3 6 (7454042927857) false = box12112_24_gram604_left := by decide +kernel

private def box12112_24_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram604_run0 0 0 3 6 (7454042927857) true).map Grid.toRows)
private def box12112_24_gram604_right : Option (Grid 12) := box12112_24_gram604_rightRows.map Grid.ofRows
private theorem box12112_24_gram604_right_eq : splitChild? row12112Orientation.signs box12112_24_gram604_run0 0 0 3 6 (7454042927857) true = box12112_24_gram604_right := by decide +kernel

private def box12112_24_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram604_left.bind (run row12112Orientation.signs 10 0x9071902191839063706393627683867360326130))).map Grid.toRows)
private def box12112_24_gram605_run0 : Option (Grid 12) := box12112_24_gram605_run0Rows.map Grid.ofRows
private theorem box12112_24_gram605_run0_eq : (box12112_24_gram604_left.bind (run row12112Orientation.signs 10 0x9071902191839063706393627683867360326130)) = box12112_24_gram605_run0 := by decide +kernel

private theorem box12112_24_gram605_run : box12112_24_gram604_left.bind (run row12112Orientation.signs 10 0x9071902191839063706393627683867360326130) = box12112_24_gram605_run0 :=
  box12112_24_gram605_run0_eq

private def box12112_24_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram605_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram605_left : Option (Grid 12) := box12112_24_gram605_leftRows.map Grid.ofRows
private theorem box12112_24_gram605_left_eq : splitChild? row12112Orientation.signs box12112_24_gram605_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram605_left := by decide +kernel

private def box12112_24_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram605_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram605_right : Option (Grid 12) := box12112_24_gram605_rightRows.map Grid.ofRows
private theorem box12112_24_gram605_right_eq : splitChild? row12112Orientation.signs box12112_24_gram605_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram605_right := by decide +kernel

private def box12112_24_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram605_left.bind (run row12112Orientation.signs 4 0x9071706376838632))).map Grid.toRows)
private def box12112_24_gram606_run0 : Option (Grid 12) := box12112_24_gram606_run0Rows.map Grid.ofRows
private theorem box12112_24_gram606_run0_eq : (box12112_24_gram605_left.bind (run row12112Orientation.signs 4 0x9071706376838632)) = box12112_24_gram606_run0 := by decide +kernel

private theorem box12112_24_gram606_run : box12112_24_gram605_left.bind (run row12112Orientation.signs 4 0x9071706376838632) = box12112_24_gram606_run0 :=
  box12112_24_gram606_run0_eq

private def box12112_24_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram606_run0 0 0 2 3 (96892591110765) false).map Grid.toRows)
private def box12112_24_gram606_left : Option (Grid 12) := box12112_24_gram606_leftRows.map Grid.ofRows
private theorem box12112_24_gram606_left_eq : splitChild? row12112Orientation.signs box12112_24_gram606_run0 0 0 2 3 (96892591110765) false = box12112_24_gram606_left := by decide +kernel

private def box12112_24_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram606_run0 0 0 2 3 (96892591110765) true).map Grid.toRows)
private def box12112_24_gram606_right : Option (Grid 12) := box12112_24_gram606_rightRows.map Grid.ofRows
private theorem box12112_24_gram606_right_eq : splitChild? row12112Orientation.signs box12112_24_gram606_run0 0 0 2 3 (96892591110765) true = box12112_24_gram606_right := by decide +kernel

private def box12112_24_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram606_left.bind (run row12112Orientation.signs 11 0x61946483845386324321869043106132803240212130))).map Grid.toRows)
private def box12112_24_gram607_run0 : Option (Grid 12) := box12112_24_gram607_run0Rows.map Grid.ofRows
private theorem box12112_24_gram607_run0_eq : (box12112_24_gram606_left.bind (run row12112Orientation.signs 11 0x61946483845386324321869043106132803240212130)) = box12112_24_gram607_run0 := by decide +kernel

private theorem box12112_24_gram607_run : box12112_24_gram606_left.bind (run row12112Orientation.signs 11 0x61946483845386324321869043106132803240212130) = box12112_24_gram607_run0 :=
  box12112_24_gram607_run0_eq

def box12112_24_gram607 : Tree 12 := .close 11 0x61946483845386324321869043106132803240212130
private theorem box12112_24_gram607_checked : box12112_24_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram606_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram607_run (by decide +kernel)

private def box12112_24_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram606_right.bind (run row12112Orientation.signs 19 0x6194648391838453643281326132432186904310421032109063936280326032927140212130))).map Grid.toRows)
private def box12112_24_gram608_run0 : Option (Grid 12) := box12112_24_gram608_run0Rows.map Grid.ofRows
private theorem box12112_24_gram608_run0_eq : (box12112_24_gram606_right.bind (run row12112Orientation.signs 19 0x6194648391838453643281326132432186904310421032109063936280326032927140212130)) = box12112_24_gram608_run0 := by decide +kernel

private theorem box12112_24_gram608_run : box12112_24_gram606_right.bind (run row12112Orientation.signs 19 0x6194648391838453643281326132432186904310421032109063936280326032927140212130) = box12112_24_gram608_run0 :=
  box12112_24_gram608_run0_eq

def box12112_24_gram608 : Tree 12 := .close 19 0x6194648391838453643281326132432186904310421032109063936280326032927140212130
private theorem box12112_24_gram608_checked : box12112_24_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram606_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram608_run (by decide +kernel)

def box12112_24_gram606 : Tree 12 := .split 4 0x9071706376838632 2 3 (96892591110765) box12112_24_gram607 box12112_24_gram608
private theorem box12112_24_gram606_checked : box12112_24_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram605_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram606_run box12112_24_gram606_left_eq box12112_24_gram606_right_eq box12112_24_gram607_checked box12112_24_gram608_checked

private def box12112_24_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram605_right.bind (run row12112Orientation.signs 12 0x619464838453918243214310863240218690428581328032))).map Grid.toRows)
private def box12112_24_gram609_run0 : Option (Grid 12) := box12112_24_gram609_run0Rows.map Grid.ofRows
private theorem box12112_24_gram609_run0_eq : (box12112_24_gram605_right.bind (run row12112Orientation.signs 12 0x619464838453918243214310863240218690428581328032)) = box12112_24_gram609_run0 := by decide +kernel

private theorem box12112_24_gram609_run : box12112_24_gram605_right.bind (run row12112Orientation.signs 12 0x619464838453918243214310863240218690428581328032) = box12112_24_gram609_run0 :=
  box12112_24_gram609_run0_eq

def box12112_24_gram609 : Tree 12 := .close 12 0x619464838453918243214310863240218690428581328032
private theorem box12112_24_gram609_checked : box12112_24_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram605_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram609_run (by decide +kernel)

def box12112_24_gram605 : Tree 12 := .split 10 0x9071902191839063706393627683867360326130 2 8 (-83406183512807) box12112_24_gram606 box12112_24_gram609
private theorem box12112_24_gram605_checked : box12112_24_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram604_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram605_run box12112_24_gram605_left_eq box12112_24_gram605_right_eq box12112_24_gram606_checked box12112_24_gram609_checked

private def box12112_24_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram604_right.bind (run row12112Orientation.signs 10 0x9071918390637063936290217683867360326130))).map Grid.toRows)
private def box12112_24_gram610_run0 : Option (Grid 12) := box12112_24_gram610_run0Rows.map Grid.ofRows
private theorem box12112_24_gram610_run0_eq : (box12112_24_gram604_right.bind (run row12112Orientation.signs 10 0x9071918390637063936290217683867360326130)) = box12112_24_gram610_run0 := by decide +kernel

private theorem box12112_24_gram610_run : box12112_24_gram604_right.bind (run row12112Orientation.signs 10 0x9071918390637063936290217683867360326130) = box12112_24_gram610_run0 :=
  box12112_24_gram610_run0_eq

private def box12112_24_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram610_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram610_left : Option (Grid 12) := box12112_24_gram610_leftRows.map Grid.ofRows
private theorem box12112_24_gram610_left_eq : splitChild? row12112Orientation.signs box12112_24_gram610_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram610_left := by decide +kernel

private def box12112_24_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram610_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram610_right : Option (Grid 12) := box12112_24_gram610_rightRows.map Grid.ofRows
private theorem box12112_24_gram610_right_eq : splitChild? row12112Orientation.signs box12112_24_gram610_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram610_right := by decide +kernel

private theorem box12112_24_gram611_run : box12112_24_gram610_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram610_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram610_left

private def box12112_24_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram610_left 0 0 2 3 (96892591110765) false).map Grid.toRows)
private def box12112_24_gram611_left : Option (Grid 12) := box12112_24_gram611_leftRows.map Grid.ofRows
private theorem box12112_24_gram611_left_eq : splitChild? row12112Orientation.signs box12112_24_gram610_left 0 0 2 3 (96892591110765) false = box12112_24_gram611_left := by decide +kernel

private def box12112_24_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram610_left 0 0 2 3 (96892591110765) true).map Grid.toRows)
private def box12112_24_gram611_right : Option (Grid 12) := box12112_24_gram611_rightRows.map Grid.ofRows
private theorem box12112_24_gram611_right_eq : splitChild? row12112Orientation.signs box12112_24_gram610_left 0 0 2 3 (96892591110765) true = box12112_24_gram611_right := by decide +kernel

private def box12112_24_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram611_left.bind (run row12112Orientation.signs 12 0x619464838453863243218690431042106132803240212130))).map Grid.toRows)
private def box12112_24_gram612_run0 : Option (Grid 12) := box12112_24_gram612_run0Rows.map Grid.ofRows
private theorem box12112_24_gram612_run0_eq : (box12112_24_gram611_left.bind (run row12112Orientation.signs 12 0x619464838453863243218690431042106132803240212130)) = box12112_24_gram612_run0 := by decide +kernel

private theorem box12112_24_gram612_run : box12112_24_gram611_left.bind (run row12112Orientation.signs 12 0x619464838453863243218690431042106132803240212130) = box12112_24_gram612_run0 :=
  box12112_24_gram612_run0_eq

def box12112_24_gram612 : Tree 12 := .close 12 0x619464838453863243218690431042106132803240212130
private theorem box12112_24_gram612_checked : box12112_24_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram611_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram612_run (by decide +kernel)

private def box12112_24_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram611_right.bind (run row12112Orientation.signs 18 0x619464839183845386328132613243218690532043104210321050828032603240212130))).map Grid.toRows)
private def box12112_24_gram613_run0 : Option (Grid 12) := box12112_24_gram613_run0Rows.map Grid.ofRows
private theorem box12112_24_gram613_run0_eq : (box12112_24_gram611_right.bind (run row12112Orientation.signs 18 0x619464839183845386328132613243218690532043104210321050828032603240212130)) = box12112_24_gram613_run0 := by decide +kernel

private theorem box12112_24_gram613_run : box12112_24_gram611_right.bind (run row12112Orientation.signs 18 0x619464839183845386328132613243218690532043104210321050828032603240212130) = box12112_24_gram613_run0 :=
  box12112_24_gram613_run0_eq

def box12112_24_gram613 : Tree 12 := .close 18 0x619464839183845386328132613243218690532043104210321050828032603240212130
private theorem box12112_24_gram613_checked : box12112_24_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram611_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram613_run (by decide +kernel)

def box12112_24_gram611 : Tree 12 := .split 0 0x0 2 3 (96892591110765) box12112_24_gram612 box12112_24_gram613
private theorem box12112_24_gram611_checked : box12112_24_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram610_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram611_run box12112_24_gram611_left_eq box12112_24_gram611_right_eq box12112_24_gram612_checked box12112_24_gram613_checked

private def box12112_24_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram610_right.bind (run row12112Orientation.signs 20 0x43626432428142518431432143105496658286329571752140218690428572837183518281328032))).map Grid.toRows)
private def box12112_24_gram614_run0 : Option (Grid 12) := box12112_24_gram614_run0Rows.map Grid.ofRows
private theorem box12112_24_gram614_run0_eq : (box12112_24_gram610_right.bind (run row12112Orientation.signs 20 0x43626432428142518431432143105496658286329571752140218690428572837183518281328032)) = box12112_24_gram614_run0 := by decide +kernel

private theorem box12112_24_gram614_run : box12112_24_gram610_right.bind (run row12112Orientation.signs 20 0x43626432428142518431432143105496658286329571752140218690428572837183518281328032) = box12112_24_gram614_run0 :=
  box12112_24_gram614_run0_eq

def box12112_24_gram614 : Tree 12 := .close 20 0x43626432428142518431432143105496658286329571752140218690428572837183518281328032
private theorem box12112_24_gram614_checked : box12112_24_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram610_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram614_run (by decide +kernel)

def box12112_24_gram610 : Tree 12 := .split 10 0x9071918390637063936290217683867360326130 2 8 (-83406183512807) box12112_24_gram611 box12112_24_gram614
private theorem box12112_24_gram610_checked : box12112_24_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram604_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram610_run box12112_24_gram610_left_eq box12112_24_gram610_right_eq box12112_24_gram611_checked box12112_24_gram614_checked

def box12112_24_gram604 : Tree 12 := .split 3 0x927142858132 3 6 (7454042927857) box12112_24_gram605 box12112_24_gram610
private theorem box12112_24_gram604_checked : box12112_24_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram600_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram604_run box12112_24_gram604_left_eq box12112_24_gram604_right_eq box12112_24_gram605_checked box12112_24_gram610_checked

def box12112_24_gram600 : Tree 12 := .split 1 0x7263 2 8 (-94769787918477) box12112_24_gram601 box12112_24_gram604
private theorem box12112_24_gram600_checked : box12112_24_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram590_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram600_run box12112_24_gram600_left_eq box12112_24_gram600_right_eq box12112_24_gram601_checked box12112_24_gram604_checked

def box12112_24_gram590 : Tree 12 := .split 1 0x7283 3 6 (-4354727560768) box12112_24_gram591 box12112_24_gram600
private theorem box12112_24_gram590_checked : box12112_24_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram589_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram590_run box12112_24_gram590_left_eq box12112_24_gram590_right_eq box12112_24_gram591_checked box12112_24_gram600_checked

private def box12112_24_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram589_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_24_gram615_run0 : Option (Grid 12) := box12112_24_gram615_run0Rows.map Grid.ofRows
private theorem box12112_24_gram615_run0_eq : (box12112_24_gram589_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_24_gram615_run0 := by decide +kernel

private theorem box12112_24_gram615_run : box12112_24_gram589_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_24_gram615_run0 :=
  box12112_24_gram615_run0_eq

def box12112_24_gram615 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_24_gram615_checked : box12112_24_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram589_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram615_run (by decide +kernel)

def box12112_24_gram589 : Tree 12 := .split 7 0x4251513250325120506365326032 2 8 (-72042579107137) box12112_24_gram590 box12112_24_gram615
private theorem box12112_24_gram589_checked : box12112_24_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram581_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram589_run box12112_24_gram589_left_eq box12112_24_gram589_right_eq box12112_24_gram590_checked box12112_24_gram615_checked

def box12112_24_gram581 : Tree 12 := .split 13 0x3210213042103210213032102130321021303210213032102130 3 6 (-27972268538019) box12112_24_gram582 box12112_24_gram589
theorem box12112_24_gram581_checked : box12112_24_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram379_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram581_run box12112_24_gram581_left_eq box12112_24_gram581_right_eq box12112_24_gram582_checked box12112_24_gram589_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
