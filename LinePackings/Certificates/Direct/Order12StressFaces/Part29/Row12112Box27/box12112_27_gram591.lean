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
private def box12112_27_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram373_right.bind (run row12112Orientation.signs 13 0x3210213032102130421032102130321021303210213032102130))).map Grid.toRows)
private def box12112_27_gram591_run0 : Option (Grid 12) := box12112_27_gram591_run0Rows.map Grid.ofRows
private theorem box12112_27_gram591_run0_eq : (box12112_27_gram373_right.bind (run row12112Orientation.signs 13 0x3210213032102130421032102130321021303210213032102130)) = box12112_27_gram591_run0 := by decide +kernel

private theorem box12112_27_gram591_run : box12112_27_gram373_right.bind (run row12112Orientation.signs 13 0x3210213032102130421032102130321021303210213032102130) = box12112_27_gram591_run0 :=
  box12112_27_gram591_run0_eq

private def box12112_27_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram591_run0 0 0 3 6 (-26525512361762) false).map Grid.toRows)
private def box12112_27_gram591_left : Option (Grid 12) := box12112_27_gram591_leftRows.map Grid.ofRows
private theorem box12112_27_gram591_left_eq : splitChild? row12112Orientation.signs box12112_27_gram591_run0 0 0 3 6 (-26525512361762) false = box12112_27_gram591_left := by decide +kernel

private def box12112_27_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram591_run0 0 0 3 6 (-26525512361762) true).map Grid.toRows)
private def box12112_27_gram591_right : Option (Grid 12) := box12112_27_gram591_rightRows.map Grid.ofRows
private theorem box12112_27_gram591_right_eq : splitChild? row12112Orientation.signs box12112_27_gram591_run0 0 0 3 6 (-26525512361762) true = box12112_27_gram591_right := by decide +kernel

private theorem box12112_27_gram592_run : box12112_27_gram591_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram591_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram591_left

private def box12112_27_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram591_left 0 0 2 8 (-73412560012547) false).map Grid.toRows)
private def box12112_27_gram592_left : Option (Grid 12) := box12112_27_gram592_leftRows.map Grid.ofRows
private theorem box12112_27_gram592_left_eq : splitChild? row12112Orientation.signs box12112_27_gram591_left 0 0 2 8 (-73412560012547) false = box12112_27_gram592_left := by decide +kernel

private def box12112_27_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram591_left 0 0 2 8 (-73412560012547) true).map Grid.toRows)
private def box12112_27_gram592_right : Option (Grid 12) := box12112_27_gram592_rightRows.map Grid.ofRows
private theorem box12112_27_gram592_right_eq : splitChild? row12112Orientation.signs box12112_27_gram591_left 0 0 2 8 (-73412560012547) true = box12112_27_gram592_right := by decide +kernel

private def box12112_27_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram592_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_27_gram593_run0 : Option (Grid 12) := box12112_27_gram593_run0Rows.map Grid.ofRows
private theorem box12112_27_gram593_run0_eq : (box12112_27_gram592_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_27_gram593_run0 := by decide +kernel

private theorem box12112_27_gram593_run : box12112_27_gram592_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_27_gram593_run0 :=
  box12112_27_gram593_run0_eq

private def box12112_27_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram593_run0 0 0 3 6 (-50053684699561) false).map Grid.toRows)
private def box12112_27_gram593_left : Option (Grid 12) := box12112_27_gram593_leftRows.map Grid.ofRows
private theorem box12112_27_gram593_left_eq : splitChild? row12112Orientation.signs box12112_27_gram593_run0 0 0 3 6 (-50053684699561) false = box12112_27_gram593_left := by decide +kernel

private def box12112_27_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram593_run0 0 0 3 6 (-50053684699561) true).map Grid.toRows)
private def box12112_27_gram593_right : Option (Grid 12) := box12112_27_gram593_rightRows.map Grid.ofRows
private theorem box12112_27_gram593_right_eq : splitChild? row12112Orientation.signs box12112_27_gram593_run0 0 0 3 6 (-50053684699561) true = box12112_27_gram593_right := by decide +kernel

private def box12112_27_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram593_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_27_gram594_run0 : Option (Grid 12) := box12112_27_gram594_run0Rows.map Grid.ofRows
private theorem box12112_27_gram594_run0_eq : (box12112_27_gram593_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_27_gram594_run0 := by decide +kernel

private theorem box12112_27_gram594_run : box12112_27_gram593_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_27_gram594_run0 :=
  box12112_27_gram594_run0_eq

def box12112_27_gram594 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_27_gram594_checked : box12112_27_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram593_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram594_run (by decide +kernel)

private def box12112_27_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram593_right.bind (run row12112Orientation.signs 3 0x867372636532))).map Grid.toRows)
private def box12112_27_gram595_run0 : Option (Grid 12) := box12112_27_gram595_run0Rows.map Grid.ofRows
private theorem box12112_27_gram595_run0_eq : (box12112_27_gram593_right.bind (run row12112Orientation.signs 3 0x867372636532)) = box12112_27_gram595_run0 := by decide +kernel

private theorem box12112_27_gram595_run : box12112_27_gram593_right.bind (run row12112Orientation.signs 3 0x867372636532) = box12112_27_gram595_run0 :=
  box12112_27_gram595_run0_eq

private def box12112_27_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram595_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram595_left : Option (Grid 12) := box12112_27_gram595_leftRows.map Grid.ofRows
private theorem box12112_27_gram595_left_eq : splitChild? row12112Orientation.signs box12112_27_gram595_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram595_left := by decide +kernel

private def box12112_27_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram595_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram595_right : Option (Grid 12) := box12112_27_gram595_rightRows.map Grid.ofRows
private theorem box12112_27_gram595_right_eq : splitChild? row12112Orientation.signs box12112_27_gram595_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram595_right := by decide +kernel

private def box12112_27_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram595_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_27_gram596_run0 : Option (Grid 12) := box12112_27_gram596_run0Rows.map Grid.ofRows
private theorem box12112_27_gram596_run0_eq : (box12112_27_gram595_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_27_gram596_run0 := by decide +kernel

private theorem box12112_27_gram596_run : box12112_27_gram595_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_27_gram596_run0 :=
  box12112_27_gram596_run0_eq

def box12112_27_gram596 : Tree 12 := .close 2 0x82968632
private theorem box12112_27_gram596_checked : box12112_27_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram595_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram596_run (by decide +kernel)

private def box12112_27_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram595_right.bind (run row12112Orientation.signs 26 0x82969285958295628632927182969286728391828632829686328296927191839362927191838173936271329271928672838132))).map Grid.toRows)
private def box12112_27_gram597_run0 : Option (Grid 12) := box12112_27_gram597_run0Rows.map Grid.ofRows
private theorem box12112_27_gram597_run0_eq : (box12112_27_gram595_right.bind (run row12112Orientation.signs 26 0x82969285958295628632927182969286728391828632829686328296927191839362927191838173936271329271928672838132)) = box12112_27_gram597_run0 := by decide +kernel

private theorem box12112_27_gram597_run : box12112_27_gram595_right.bind (run row12112Orientation.signs 26 0x82969285958295628632927182969286728391828632829686328296927191839362927191838173936271329271928672838132) = box12112_27_gram597_run0 :=
  box12112_27_gram597_run0_eq

def box12112_27_gram597 : Tree 12 := .close 26 0x82969285958295628632927182969286728391828632829686328296927191839362927191838173936271329271928672838132
private theorem box12112_27_gram597_checked : box12112_27_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram595_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram597_run (by decide +kernel)

def box12112_27_gram595 : Tree 12 := .split 3 0x867372636532 2 8 (-96003797649718) box12112_27_gram596 box12112_27_gram597
private theorem box12112_27_gram595_checked : box12112_27_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram593_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram595_run box12112_27_gram595_left_eq box12112_27_gram595_right_eq box12112_27_gram596_checked box12112_27_gram597_checked

def box12112_27_gram593 : Tree 12 := .split 3 0x927172838632 3 6 (-50053684699561) box12112_27_gram594 box12112_27_gram595
private theorem box12112_27_gram593_checked : box12112_27_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram592_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram593_run box12112_27_gram593_left_eq box12112_27_gram593_right_eq box12112_27_gram594_checked box12112_27_gram595_checked

private def box12112_27_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram592_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_27_gram598_run0 : Option (Grid 12) := box12112_27_gram598_run0Rows.map Grid.ofRows
private theorem box12112_27_gram598_run0_eq : (box12112_27_gram592_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_27_gram598_run0 := by decide +kernel

private theorem box12112_27_gram598_run : box12112_27_gram592_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_27_gram598_run0 :=
  box12112_27_gram598_run0_eq

def box12112_27_gram598 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_27_gram598_checked : box12112_27_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram592_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram598_run (by decide +kernel)

def box12112_27_gram592 : Tree 12 := .split 0 0x0 2 8 (-73412560012547) box12112_27_gram593 box12112_27_gram598
private theorem box12112_27_gram592_checked : box12112_27_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram591_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram592_run box12112_27_gram592_left_eq box12112_27_gram592_right_eq box12112_27_gram593_checked box12112_27_gram598_checked

private def box12112_27_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram591_right.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_27_gram599_run0 : Option (Grid 12) := box12112_27_gram599_run0Rows.map Grid.ofRows
private theorem box12112_27_gram599_run0_eq : (box12112_27_gram591_right.bind (run row12112Orientation.signs 1 0x6032)) = box12112_27_gram599_run0 := by decide +kernel

private theorem box12112_27_gram599_run : box12112_27_gram591_right.bind (run row12112Orientation.signs 1 0x6032) = box12112_27_gram599_run0 :=
  box12112_27_gram599_run0_eq

private def box12112_27_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram599_run0 0 0 2 8 (-73412560012547) false).map Grid.toRows)
private def box12112_27_gram599_left : Option (Grid 12) := box12112_27_gram599_leftRows.map Grid.ofRows
private theorem box12112_27_gram599_left_eq : splitChild? row12112Orientation.signs box12112_27_gram599_run0 0 0 2 8 (-73412560012547) false = box12112_27_gram599_left := by decide +kernel

private def box12112_27_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram599_run0 0 0 2 8 (-73412560012547) true).map Grid.toRows)
private def box12112_27_gram599_right : Option (Grid 12) := box12112_27_gram599_rightRows.map Grid.ofRows
private theorem box12112_27_gram599_right_eq : splitChild? row12112Orientation.signs box12112_27_gram599_run0 0 0 2 8 (-73412560012547) true = box12112_27_gram599_right := by decide +kernel

private def box12112_27_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram599_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_27_gram600_run0 : Option (Grid 12) := box12112_27_gram600_run0Rows.map Grid.ofRows
private theorem box12112_27_gram600_run0_eq : (box12112_27_gram599_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_27_gram600_run0 := by decide +kernel

private theorem box12112_27_gram600_run : box12112_27_gram599_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_27_gram600_run0 :=
  box12112_27_gram600_run0_eq

private def box12112_27_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram600_run0 0 0 3 6 (-2997340023963) false).map Grid.toRows)
private def box12112_27_gram600_left : Option (Grid 12) := box12112_27_gram600_leftRows.map Grid.ofRows
private theorem box12112_27_gram600_left_eq : splitChild? row12112Orientation.signs box12112_27_gram600_run0 0 0 3 6 (-2997340023963) false = box12112_27_gram600_left := by decide +kernel

private def box12112_27_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram600_run0 0 0 3 6 (-2997340023963) true).map Grid.toRows)
private def box12112_27_gram600_right : Option (Grid 12) := box12112_27_gram600_rightRows.map Grid.ofRows
private theorem box12112_27_gram600_right_eq : splitChild? row12112Orientation.signs box12112_27_gram600_run0 0 0 3 6 (-2997340023963) true = box12112_27_gram600_right := by decide +kernel

private def box12112_27_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram600_left.bind (run row12112Orientation.signs 5 0x93629271867372636532))).map Grid.toRows)
private def box12112_27_gram601_run0 : Option (Grid 12) := box12112_27_gram601_run0Rows.map Grid.ofRows
private theorem box12112_27_gram601_run0_eq : (box12112_27_gram600_left.bind (run row12112Orientation.signs 5 0x93629271867372636532)) = box12112_27_gram601_run0 := by decide +kernel

private theorem box12112_27_gram601_run : box12112_27_gram600_left.bind (run row12112Orientation.signs 5 0x93629271867372636532) = box12112_27_gram601_run0 :=
  box12112_27_gram601_run0_eq

private def box12112_27_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram601_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram601_left : Option (Grid 12) := box12112_27_gram601_leftRows.map Grid.ofRows
private theorem box12112_27_gram601_left_eq : splitChild? row12112Orientation.signs box12112_27_gram601_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram601_left := by decide +kernel

private def box12112_27_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram601_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram601_right : Option (Grid 12) := box12112_27_gram601_rightRows.map Grid.ofRows
private theorem box12112_27_gram601_right_eq : splitChild? row12112Orientation.signs box12112_27_gram601_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram601_right := by decide +kernel

private def box12112_27_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram601_left.bind (run row12112Orientation.signs 10 0x9286928586929562927192867283918386328132))).map Grid.toRows)
private def box12112_27_gram602_run0 : Option (Grid 12) := box12112_27_gram602_run0Rows.map Grid.ofRows
private theorem box12112_27_gram602_run0_eq : (box12112_27_gram601_left.bind (run row12112Orientation.signs 10 0x9286928586929562927192867283918386328132)) = box12112_27_gram602_run0 := by decide +kernel

private theorem box12112_27_gram602_run : box12112_27_gram601_left.bind (run row12112Orientation.signs 10 0x9286928586929562927192867283918386328132) = box12112_27_gram602_run0 :=
  box12112_27_gram602_run0_eq

def box12112_27_gram602 : Tree 12 := .close 10 0x9286928586929562927192867283918386328132
private theorem box12112_27_gram602_checked : box12112_27_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram601_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram602_run (by decide +kernel)

private def box12112_27_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram601_right.bind (run row12112Orientation.signs 1 0x8132))).map Grid.toRows)
private def box12112_27_gram603_run0 : Option (Grid 12) := box12112_27_gram603_run0Rows.map Grid.ofRows
private theorem box12112_27_gram603_run0_eq : (box12112_27_gram601_right.bind (run row12112Orientation.signs 1 0x8132)) = box12112_27_gram603_run0 := by decide +kernel

private theorem box12112_27_gram603_run : box12112_27_gram601_right.bind (run row12112Orientation.signs 1 0x8132) = box12112_27_gram603_run0 :=
  box12112_27_gram603_run0_eq

private def box12112_27_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram603_run0 0 0 3 6 (-14761426192863) false).map Grid.toRows)
private def box12112_27_gram603_left : Option (Grid 12) := box12112_27_gram603_leftRows.map Grid.ofRows
private theorem box12112_27_gram603_left_eq : splitChild? row12112Orientation.signs box12112_27_gram603_run0 0 0 3 6 (-14761426192863) false = box12112_27_gram603_left := by decide +kernel

private def box12112_27_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram603_run0 0 0 3 6 (-14761426192863) true).map Grid.toRows)
private def box12112_27_gram603_right : Option (Grid 12) := box12112_27_gram603_rightRows.map Grid.ofRows
private theorem box12112_27_gram603_right_eq : splitChild? row12112Orientation.signs box12112_27_gram603_run0 0 0 3 6 (-14761426192863) true = box12112_27_gram603_right := by decide +kernel

private def box12112_27_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram603_left.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_27_gram604_run0 : Option (Grid 12) := box12112_27_gram604_run0Rows.map Grid.ofRows
private theorem box12112_27_gram604_run0_eq : (box12112_27_gram603_left.bind (run row12112Orientation.signs 1 0x6130)) = box12112_27_gram604_run0 := by decide +kernel

private theorem box12112_27_gram604_run : box12112_27_gram603_left.bind (run row12112Orientation.signs 1 0x6130) = box12112_27_gram604_run0 :=
  box12112_27_gram604_run0_eq

private def box12112_27_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram604_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram604_left : Option (Grid 12) := box12112_27_gram604_leftRows.map Grid.ofRows
private theorem box12112_27_gram604_left_eq : splitChild? row12112Orientation.signs box12112_27_gram604_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram604_left := by decide +kernel

private def box12112_27_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram604_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram604_right : Option (Grid 12) := box12112_27_gram604_rightRows.map Grid.ofRows
private theorem box12112_27_gram604_right_eq : splitChild? row12112Orientation.signs box12112_27_gram604_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram604_right := by decide +kernel

private def box12112_27_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram604_left.bind (run row12112Orientation.signs 7 0x8296928692717283918386328132))).map Grid.toRows)
private def box12112_27_gram605_run0 : Option (Grid 12) := box12112_27_gram605_run0Rows.map Grid.ofRows
private theorem box12112_27_gram605_run0_eq : (box12112_27_gram604_left.bind (run row12112Orientation.signs 7 0x8296928692717283918386328132)) = box12112_27_gram605_run0 := by decide +kernel

private theorem box12112_27_gram605_run : box12112_27_gram604_left.bind (run row12112Orientation.signs 7 0x8296928692717283918386328132) = box12112_27_gram605_run0 :=
  box12112_27_gram605_run0_eq

def box12112_27_gram605 : Tree 12 := .close 7 0x8296928692717283918386328132
private theorem box12112_27_gram605_checked : box12112_27_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram604_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram605_run (by decide +kernel)

private def box12112_27_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram604_right.bind (run row12112Orientation.signs 14 0x61946483845391828632432143108673763240214285728353828132))).map Grid.toRows)
private def box12112_27_gram606_run0 : Option (Grid 12) := box12112_27_gram606_run0Rows.map Grid.ofRows
private theorem box12112_27_gram606_run0_eq : (box12112_27_gram604_right.bind (run row12112Orientation.signs 14 0x61946483845391828632432143108673763240214285728353828132)) = box12112_27_gram606_run0 := by decide +kernel

private theorem box12112_27_gram606_run : box12112_27_gram604_right.bind (run row12112Orientation.signs 14 0x61946483845391828632432143108673763240214285728353828132) = box12112_27_gram606_run0 :=
  box12112_27_gram606_run0_eq

def box12112_27_gram606 : Tree 12 := .close 14 0x61946483845391828632432143108673763240214285728353828132
private theorem box12112_27_gram606_checked : box12112_27_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram604_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram606_run (by decide +kernel)

def box12112_27_gram604 : Tree 12 := .split 1 0x6130 2 8 (-84708178831133) box12112_27_gram605 box12112_27_gram606
private theorem box12112_27_gram604_checked : box12112_27_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram603_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram604_run box12112_27_gram604_left_eq box12112_27_gram604_right_eq box12112_27_gram605_checked box12112_27_gram606_checked

private def box12112_27_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram603_right.bind (run row12112Orientation.signs 8 0x93629271613091838673613260326130))).map Grid.toRows)
private def box12112_27_gram607_run0 : Option (Grid 12) := box12112_27_gram607_run0Rows.map Grid.ofRows
private theorem box12112_27_gram607_run0_eq : (box12112_27_gram603_right.bind (run row12112Orientation.signs 8 0x93629271613091838673613260326130)) = box12112_27_gram607_run0 := by decide +kernel

private theorem box12112_27_gram607_run : box12112_27_gram603_right.bind (run row12112Orientation.signs 8 0x93629271613091838673613260326130) = box12112_27_gram607_run0 :=
  box12112_27_gram607_run0_eq

private def box12112_27_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram607_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram607_left : Option (Grid 12) := box12112_27_gram607_leftRows.map Grid.ofRows
private theorem box12112_27_gram607_left_eq : splitChild? row12112Orientation.signs box12112_27_gram607_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram607_left := by decide +kernel

private def box12112_27_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram607_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram607_right : Option (Grid 12) := box12112_27_gram607_rightRows.map Grid.ofRows
private theorem box12112_27_gram607_right_eq : splitChild? row12112Orientation.signs box12112_27_gram607_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram607_right := by decide +kernel

private def box12112_27_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram607_left.bind (run row12112Orientation.signs 32 0x9862863282919261326163216198928691838163869293829362927192869183718381638690938293629271907190319183706393629271928676837283918386328132))).map Grid.toRows)
private def box12112_27_gram608_run0 : Option (Grid 12) := box12112_27_gram608_run0Rows.map Grid.ofRows
private theorem box12112_27_gram608_run0_eq : (box12112_27_gram607_left.bind (run row12112Orientation.signs 32 0x9862863282919261326163216198928691838163869293829362927192869183718381638690938293629271907190319183706393629271928676837283918386328132)) = box12112_27_gram608_run0 := by decide +kernel

private def box12112_27_gram608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram608_run0.bind (run row12112Orientation.signs 2 0x98628632))).map Grid.toRows)
private def box12112_27_gram608_run32 : Option (Grid 12) := box12112_27_gram608_run32Rows.map Grid.ofRows
private theorem box12112_27_gram608_run32_eq : (box12112_27_gram608_run0.bind (run row12112Orientation.signs 2 0x98628632)) = box12112_27_gram608_run32 := by decide +kernel

private theorem box12112_27_gram608_run : box12112_27_gram607_left.bind (run row12112Orientation.signs 34 0x9862863282919261326163216198928691838163869293829362927192869183718381638690938293629271907190319183706393629271928676837283918386328132) = box12112_27_gram608_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x9862863282919261326163216198928691838163869293829362927192869183718381638690938293629271907190319183706393629271928676837283918386328132 box12112_27_gram608_run0_eq (box12112_27_gram608_run32_eq)

def box12112_27_gram608 : Tree 12 := .close 34 0x9862863282919261326163216198928691838163869293829362927192869183718381638690938293629271907190319183706393629271928676837283918386328132
private theorem box12112_27_gram608_checked : box12112_27_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram607_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram608_run (by decide +kernel)

private def box12112_27_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram607_right.bind (run row12112Orientation.signs 12 0x619464838453432143108652653240214285538291828132))).map Grid.toRows)
private def box12112_27_gram609_run0 : Option (Grid 12) := box12112_27_gram609_run0Rows.map Grid.ofRows
private theorem box12112_27_gram609_run0_eq : (box12112_27_gram607_right.bind (run row12112Orientation.signs 12 0x619464838453432143108652653240214285538291828132)) = box12112_27_gram609_run0 := by decide +kernel

private theorem box12112_27_gram609_run : box12112_27_gram607_right.bind (run row12112Orientation.signs 12 0x619464838453432143108652653240214285538291828132) = box12112_27_gram609_run0 :=
  box12112_27_gram609_run0_eq

def box12112_27_gram609 : Tree 12 := .close 12 0x619464838453432143108652653240214285538291828132
private theorem box12112_27_gram609_checked : box12112_27_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram607_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram609_run (by decide +kernel)

def box12112_27_gram607 : Tree 12 := .split 8 0x93629271613091838673613260326130 2 8 (-84708178831133) box12112_27_gram608 box12112_27_gram609
private theorem box12112_27_gram607_checked : box12112_27_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram603_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram607_run box12112_27_gram607_left_eq box12112_27_gram607_right_eq box12112_27_gram608_checked box12112_27_gram609_checked

def box12112_27_gram603 : Tree 12 := .split 1 0x8132 3 6 (-14761426192863) box12112_27_gram604 box12112_27_gram607
private theorem box12112_27_gram603_checked : box12112_27_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram601_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram603_run box12112_27_gram603_left_eq box12112_27_gram603_right_eq box12112_27_gram604_checked box12112_27_gram607_checked

def box12112_27_gram601 : Tree 12 := .split 5 0x93629271867372636532 2 8 (-96003797649718) box12112_27_gram602 box12112_27_gram603
private theorem box12112_27_gram601_checked : box12112_27_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram600_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram601_run box12112_27_gram601_left_eq box12112_27_gram601_right_eq box12112_27_gram602_checked box12112_27_gram603_checked

private def box12112_27_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram600_right.bind (run row12112Orientation.signs 5 0x50327263506365326130))).map Grid.toRows)
private def box12112_27_gram610_run0 : Option (Grid 12) := box12112_27_gram610_run0Rows.map Grid.ofRows
private theorem box12112_27_gram610_run0_eq : (box12112_27_gram600_right.bind (run row12112Orientation.signs 5 0x50327263506365326130)) = box12112_27_gram610_run0 := by decide +kernel

private theorem box12112_27_gram610_run : box12112_27_gram600_right.bind (run row12112Orientation.signs 5 0x50327263506365326130) = box12112_27_gram610_run0 :=
  box12112_27_gram610_run0_eq

private def box12112_27_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram610_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram610_left : Option (Grid 12) := box12112_27_gram610_leftRows.map Grid.ofRows
private theorem box12112_27_gram610_left_eq : splitChild? row12112Orientation.signs box12112_27_gram610_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram610_left := by decide +kernel

private def box12112_27_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram610_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram610_right : Option (Grid 12) := box12112_27_gram610_rightRows.map Grid.ofRows
private theorem box12112_27_gram610_right_eq : splitChild? row12112Orientation.signs box12112_27_gram610_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram610_right := by decide +kernel

private def box12112_27_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram610_left.bind (run row12112Orientation.signs 8 0x92719183936276329271728386328132))).map Grid.toRows)
private def box12112_27_gram611_run0 : Option (Grid 12) := box12112_27_gram611_run0Rows.map Grid.ofRows
private theorem box12112_27_gram611_run0_eq : (box12112_27_gram610_left.bind (run row12112Orientation.signs 8 0x92719183936276329271728386328132)) = box12112_27_gram611_run0 := by decide +kernel

private theorem box12112_27_gram611_run : box12112_27_gram610_left.bind (run row12112Orientation.signs 8 0x92719183936276329271728386328132) = box12112_27_gram611_run0 :=
  box12112_27_gram611_run0_eq

private def box12112_27_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram611_run0 0 0 3 6 (8766746144936) false).map Grid.toRows)
private def box12112_27_gram611_left : Option (Grid 12) := box12112_27_gram611_leftRows.map Grid.ofRows
private theorem box12112_27_gram611_left_eq : splitChild? row12112Orientation.signs box12112_27_gram611_run0 0 0 3 6 (8766746144936) false = box12112_27_gram611_left := by decide +kernel

private def box12112_27_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram611_run0 0 0 3 6 (8766746144936) true).map Grid.toRows)
private def box12112_27_gram611_right : Option (Grid 12) := box12112_27_gram611_rightRows.map Grid.ofRows
private theorem box12112_27_gram611_right_eq : splitChild? row12112Orientation.signs box12112_27_gram611_run0 0 0 3 6 (8766746144936) true = box12112_27_gram611_right := by decide +kernel

private def box12112_27_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram611_left.bind (run row12112Orientation.signs 5 0x80328296928686738632))).map Grid.toRows)
private def box12112_27_gram612_run0 : Option (Grid 12) := box12112_27_gram612_run0Rows.map Grid.ofRows
private theorem box12112_27_gram612_run0_eq : (box12112_27_gram611_left.bind (run row12112Orientation.signs 5 0x80328296928686738632)) = box12112_27_gram612_run0 := by decide +kernel

private theorem box12112_27_gram612_run : box12112_27_gram611_left.bind (run row12112Orientation.signs 5 0x80328296928686738632) = box12112_27_gram612_run0 :=
  box12112_27_gram612_run0_eq

def box12112_27_gram612 : Tree 12 := .close 5 0x80328296928686738632
private theorem box12112_27_gram612_checked : box12112_27_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram611_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram612_run (by decide +kernel)

private def box12112_27_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram611_right.bind (run row12112Orientation.signs 28 0x6320609880969086806390529071869092868063958290318690918390639362928690718690706390719031768391838673706393626032))).map Grid.toRows)
private def box12112_27_gram613_run0 : Option (Grid 12) := box12112_27_gram613_run0Rows.map Grid.ofRows
private theorem box12112_27_gram613_run0_eq : (box12112_27_gram611_right.bind (run row12112Orientation.signs 28 0x6320609880969086806390529071869092868063958290318690918390639362928690718690706390719031768391838673706393626032)) = box12112_27_gram613_run0 := by decide +kernel

private theorem box12112_27_gram613_run : box12112_27_gram611_right.bind (run row12112Orientation.signs 28 0x6320609880969086806390529071869092868063958290318690918390639362928690718690706390719031768391838673706393626032) = box12112_27_gram613_run0 :=
  box12112_27_gram613_run0_eq

def box12112_27_gram613 : Tree 12 := .close 28 0x6320609880969086806390529071869092868063958290318690918390639362928690718690706390719031768391838673706393626032
private theorem box12112_27_gram613_checked : box12112_27_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram611_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram613_run (by decide +kernel)

def box12112_27_gram611 : Tree 12 := .split 8 0x92719183936276329271728386328132 3 6 (8766746144936) box12112_27_gram612 box12112_27_gram613
private theorem box12112_27_gram611_checked : box12112_27_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram610_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram611_run box12112_27_gram611_left_eq box12112_27_gram611_right_eq box12112_27_gram612_checked box12112_27_gram613_checked

private def box12112_27_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram610_right.bind (run row12112Orientation.signs 2 0x92714285))).map Grid.toRows)
private def box12112_27_gram614_run0 : Option (Grid 12) := box12112_27_gram614_run0Rows.map Grid.ofRows
private theorem box12112_27_gram614_run0_eq : (box12112_27_gram610_right.bind (run row12112Orientation.signs 2 0x92714285)) = box12112_27_gram614_run0 := by decide +kernel

private theorem box12112_27_gram614_run : box12112_27_gram610_right.bind (run row12112Orientation.signs 2 0x92714285) = box12112_27_gram614_run0 :=
  box12112_27_gram614_run0_eq

private def box12112_27_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram614_run0 0 0 3 6 (8766746144936) false).map Grid.toRows)
private def box12112_27_gram614_left : Option (Grid 12) := box12112_27_gram614_leftRows.map Grid.ofRows
private theorem box12112_27_gram614_left_eq : splitChild? row12112Orientation.signs box12112_27_gram614_run0 0 0 3 6 (8766746144936) false = box12112_27_gram614_left := by decide +kernel

private def box12112_27_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram614_run0 0 0 3 6 (8766746144936) true).map Grid.toRows)
private def box12112_27_gram614_right : Option (Grid 12) := box12112_27_gram614_rightRows.map Grid.ofRows
private theorem box12112_27_gram614_right_eq : splitChild? row12112Orientation.signs box12112_27_gram614_run0 0 0 3 6 (8766746144936) true = box12112_27_gram614_right := by decide +kernel

private def box12112_27_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram614_left.bind (run row12112Orientation.signs 3 0x902186736032))).map Grid.toRows)
private def box12112_27_gram615_run0 : Option (Grid 12) := box12112_27_gram615_run0Rows.map Grid.ofRows
private theorem box12112_27_gram615_run0_eq : (box12112_27_gram614_left.bind (run row12112Orientation.signs 3 0x902186736032)) = box12112_27_gram615_run0 := by decide +kernel

private theorem box12112_27_gram615_run : box12112_27_gram614_left.bind (run row12112Orientation.signs 3 0x902186736032) = box12112_27_gram615_run0 :=
  box12112_27_gram615_run0_eq

private def box12112_27_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram615_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram615_left : Option (Grid 12) := box12112_27_gram615_leftRows.map Grid.ofRows
private theorem box12112_27_gram615_left_eq : splitChild? row12112Orientation.signs box12112_27_gram615_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram615_left := by decide +kernel

private def box12112_27_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram615_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram615_right : Option (Grid 12) := box12112_27_gram615_rightRows.map Grid.ofRows
private theorem box12112_27_gram615_right_eq : splitChild? row12112Orientation.signs box12112_27_gram615_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram615_right := by decide +kernel

private def box12112_27_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram615_left.bind (run row12112Orientation.signs 15 0x907191839063938293629271918370639362927192867683728386328132))).map Grid.toRows)
private def box12112_27_gram616_run0 : Option (Grid 12) := box12112_27_gram616_run0Rows.map Grid.ofRows
private theorem box12112_27_gram616_run0_eq : (box12112_27_gram615_left.bind (run row12112Orientation.signs 15 0x907191839063938293629271918370639362927192867683728386328132)) = box12112_27_gram616_run0 := by decide +kernel

private theorem box12112_27_gram616_run : box12112_27_gram615_left.bind (run row12112Orientation.signs 15 0x907191839063938293629271918370639362927192867683728386328132) = box12112_27_gram616_run0 :=
  box12112_27_gram616_run0_eq

private def box12112_27_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram616_run0 0 0 2 3 (98040356816453) false).map Grid.toRows)
private def box12112_27_gram616_left : Option (Grid 12) := box12112_27_gram616_leftRows.map Grid.ofRows
private theorem box12112_27_gram616_left_eq : splitChild? row12112Orientation.signs box12112_27_gram616_run0 0 0 2 3 (98040356816453) false = box12112_27_gram616_left := by decide +kernel

private def box12112_27_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram616_run0 0 0 2 3 (98040356816453) true).map Grid.toRows)
private def box12112_27_gram616_right : Option (Grid 12) := box12112_27_gram616_rightRows.map Grid.ofRows
private theorem box12112_27_gram616_right_eq : splitChild? row12112Orientation.signs box12112_27_gram616_run0 0 0 2 3 (98040356816453) true = box12112_27_gram616_right := by decide +kernel

private def box12112_27_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram616_left.bind (run row12112Orientation.signs 10 0x6194648384534321431086326132402186902130))).map Grid.toRows)
private def box12112_27_gram617_run0 : Option (Grid 12) := box12112_27_gram617_run0Rows.map Grid.ofRows
private theorem box12112_27_gram617_run0_eq : (box12112_27_gram616_left.bind (run row12112Orientation.signs 10 0x6194648384534321431086326132402186902130)) = box12112_27_gram617_run0 := by decide +kernel

private theorem box12112_27_gram617_run : box12112_27_gram616_left.bind (run row12112Orientation.signs 10 0x6194648384534321431086326132402186902130) = box12112_27_gram617_run0 :=
  box12112_27_gram617_run0_eq

def box12112_27_gram617 : Tree 12 := .close 10 0x6194648384534321431086326132402186902130
private theorem box12112_27_gram617_checked : box12112_27_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram616_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram617_run (by decide +kernel)

private def box12112_27_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram616_right.bind (run row12112Orientation.signs 14 0x61946483845386924321431042109286863261329271402186902130))).map Grid.toRows)
private def box12112_27_gram618_run0 : Option (Grid 12) := box12112_27_gram618_run0Rows.map Grid.ofRows
private theorem box12112_27_gram618_run0_eq : (box12112_27_gram616_right.bind (run row12112Orientation.signs 14 0x61946483845386924321431042109286863261329271402186902130)) = box12112_27_gram618_run0 := by decide +kernel

private theorem box12112_27_gram618_run : box12112_27_gram616_right.bind (run row12112Orientation.signs 14 0x61946483845386924321431042109286863261329271402186902130) = box12112_27_gram618_run0 :=
  box12112_27_gram618_run0_eq

def box12112_27_gram618 : Tree 12 := .close 14 0x61946483845386924321431042109286863261329271402186902130
private theorem box12112_27_gram618_checked : box12112_27_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram616_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram618_run (by decide +kernel)

def box12112_27_gram616 : Tree 12 := .split 15 0x907191839063938293629271918370639362927192867683728386328132 2 3 (98040356816453) box12112_27_gram617 box12112_27_gram618
private theorem box12112_27_gram616_checked : box12112_27_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram615_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram616_run box12112_27_gram616_left_eq box12112_27_gram616_right_eq box12112_27_gram617_checked box12112_27_gram618_checked

private def box12112_27_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram615_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310865265324021428553828132))).map Grid.toRows)
private def box12112_27_gram619_run0 : Option (Grid 12) := box12112_27_gram619_run0Rows.map Grid.ofRows
private theorem box12112_27_gram619_run0_eq : (box12112_27_gram615_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310865265324021428553828132)) = box12112_27_gram619_run0 := by decide +kernel

private theorem box12112_27_gram619_run : box12112_27_gram615_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310865265324021428553828132) = box12112_27_gram619_run0 :=
  box12112_27_gram619_run0_eq

def box12112_27_gram619 : Tree 12 := .close 13 0x6194648384539182863243214310865265324021428553828132
private theorem box12112_27_gram619_checked : box12112_27_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram615_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram619_run (by decide +kernel)

def box12112_27_gram615 : Tree 12 := .split 3 0x902186736032 2 8 (-84708178831133) box12112_27_gram616 box12112_27_gram619
private theorem box12112_27_gram615_checked : box12112_27_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram614_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram615_run box12112_27_gram615_left_eq box12112_27_gram615_right_eq box12112_27_gram616_checked box12112_27_gram619_checked

private def box12112_27_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram614_right.bind (run row12112Orientation.signs 1 0x9021))).map Grid.toRows)
private def box12112_27_gram620_run0 : Option (Grid 12) := box12112_27_gram620_run0Rows.map Grid.ofRows
private theorem box12112_27_gram620_run0_eq : (box12112_27_gram614_right.bind (run row12112Orientation.signs 1 0x9021)) = box12112_27_gram620_run0 := by decide +kernel

private theorem box12112_27_gram620_run : box12112_27_gram614_right.bind (run row12112Orientation.signs 1 0x9021) = box12112_27_gram620_run0 :=
  box12112_27_gram620_run0_eq

private def box12112_27_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram620_run0 0 0 2 8 (-84708178831133) false).map Grid.toRows)
private def box12112_27_gram620_left : Option (Grid 12) := box12112_27_gram620_leftRows.map Grid.ofRows
private theorem box12112_27_gram620_left_eq : splitChild? row12112Orientation.signs box12112_27_gram620_run0 0 0 2 8 (-84708178831133) false = box12112_27_gram620_left := by decide +kernel

private def box12112_27_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram620_run0 0 0 2 8 (-84708178831133) true).map Grid.toRows)
private def box12112_27_gram620_right : Option (Grid 12) := box12112_27_gram620_rightRows.map Grid.ofRows
private theorem box12112_27_gram620_right_eq : splitChild? row12112Orientation.signs box12112_27_gram620_run0 0 0 2 8 (-84708178831133) true = box12112_27_gram620_right := by decide +kernel

private def box12112_27_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram620_left.bind (run row12112Orientation.signs 6 0x907191837063936276838132))).map Grid.toRows)
private def box12112_27_gram621_run0 : Option (Grid 12) := box12112_27_gram621_run0Rows.map Grid.ofRows
private theorem box12112_27_gram621_run0_eq : (box12112_27_gram620_left.bind (run row12112Orientation.signs 6 0x907191837063936276838132)) = box12112_27_gram621_run0 := by decide +kernel

private theorem box12112_27_gram621_run : box12112_27_gram620_left.bind (run row12112Orientation.signs 6 0x907191837063936276838132) = box12112_27_gram621_run0 :=
  box12112_27_gram621_run0_eq

private def box12112_27_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram621_run0 0 0 2 3 (98040356816453) false).map Grid.toRows)
private def box12112_27_gram621_left : Option (Grid 12) := box12112_27_gram621_leftRows.map Grid.ofRows
private theorem box12112_27_gram621_left_eq : splitChild? row12112Orientation.signs box12112_27_gram621_run0 0 0 2 3 (98040356816453) false = box12112_27_gram621_left := by decide +kernel

private def box12112_27_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram621_run0 0 0 2 3 (98040356816453) true).map Grid.toRows)
private def box12112_27_gram621_right : Option (Grid 12) := box12112_27_gram621_rightRows.map Grid.ofRows
private theorem box12112_27_gram621_right_eq : splitChild? row12112Orientation.signs box12112_27_gram621_run0 0 0 2 3 (98040356816453) true = box12112_27_gram621_right := by decide +kernel

private def box12112_27_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram621_left.bind (run row12112Orientation.signs 15 0x619464838453863243218690431042109062865261328032603240212130))).map Grid.toRows)
private def box12112_27_gram622_run0 : Option (Grid 12) := box12112_27_gram622_run0Rows.map Grid.ofRows
private theorem box12112_27_gram622_run0_eq : (box12112_27_gram621_left.bind (run row12112Orientation.signs 15 0x619464838453863243218690431042109062865261328032603240212130)) = box12112_27_gram622_run0 := by decide +kernel

private theorem box12112_27_gram622_run : box12112_27_gram621_left.bind (run row12112Orientation.signs 15 0x619464838453863243218690431042109062865261328032603240212130) = box12112_27_gram622_run0 :=
  box12112_27_gram622_run0_eq

def box12112_27_gram622 : Tree 12 := .close 15 0x619464838453863243218690431042109062865261328032603240212130
private theorem box12112_27_gram622_checked : box12112_27_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram621_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram622_run (by decide +kernel)

private def box12112_27_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram621_right.bind (run row12112Orientation.signs 15 0x916491836430403143214021213043104210321081326132603240212130))).map Grid.toRows)
private def box12112_27_gram623_run0 : Option (Grid 12) := box12112_27_gram623_run0Rows.map Grid.ofRows
private theorem box12112_27_gram623_run0_eq : (box12112_27_gram621_right.bind (run row12112Orientation.signs 15 0x916491836430403143214021213043104210321081326132603240212130)) = box12112_27_gram623_run0 := by decide +kernel

private theorem box12112_27_gram623_run : box12112_27_gram621_right.bind (run row12112Orientation.signs 15 0x916491836430403143214021213043104210321081326132603240212130) = box12112_27_gram623_run0 :=
  box12112_27_gram623_run0_eq

def box12112_27_gram623 : Tree 12 := .close 15 0x916491836430403143214021213043104210321081326132603240212130
private theorem box12112_27_gram623_checked : box12112_27_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram621_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram623_run (by decide +kernel)

def box12112_27_gram621 : Tree 12 := .split 6 0x907191837063936276838132 2 3 (98040356816453) box12112_27_gram622 box12112_27_gram623
private theorem box12112_27_gram621_checked : box12112_27_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram620_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram621_run box12112_27_gram621_left_eq box12112_27_gram621_right_eq box12112_27_gram622_checked box12112_27_gram623_checked

private def box12112_27_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram620_right.bind (run row12112Orientation.signs 14 0x61946483845391828632432143108673763240214285728353828132))).map Grid.toRows)
private def box12112_27_gram624_run0 : Option (Grid 12) := box12112_27_gram624_run0Rows.map Grid.ofRows
private theorem box12112_27_gram624_run0_eq : (box12112_27_gram620_right.bind (run row12112Orientation.signs 14 0x61946483845391828632432143108673763240214285728353828132)) = box12112_27_gram624_run0 := by decide +kernel

private theorem box12112_27_gram624_run : box12112_27_gram620_right.bind (run row12112Orientation.signs 14 0x61946483845391828632432143108673763240214285728353828132) = box12112_27_gram624_run0 :=
  box12112_27_gram624_run0_eq

def box12112_27_gram624 : Tree 12 := .close 14 0x61946483845391828632432143108673763240214285728353828132
private theorem box12112_27_gram624_checked : box12112_27_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram620_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram624_run (by decide +kernel)

def box12112_27_gram620 : Tree 12 := .split 1 0x9021 2 8 (-84708178831133) box12112_27_gram621 box12112_27_gram624
private theorem box12112_27_gram620_checked : box12112_27_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram614_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram620_run box12112_27_gram620_left_eq box12112_27_gram620_right_eq box12112_27_gram621_checked box12112_27_gram624_checked

def box12112_27_gram614 : Tree 12 := .split 2 0x92714285 3 6 (8766746144936) box12112_27_gram615 box12112_27_gram620
private theorem box12112_27_gram614_checked : box12112_27_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram610_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram614_run box12112_27_gram614_left_eq box12112_27_gram614_right_eq box12112_27_gram615_checked box12112_27_gram620_checked

def box12112_27_gram610 : Tree 12 := .split 5 0x50327263506365326130 2 8 (-96003797649718) box12112_27_gram611 box12112_27_gram614
private theorem box12112_27_gram610_checked : box12112_27_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram600_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram610_run box12112_27_gram610_left_eq box12112_27_gram610_right_eq box12112_27_gram611_checked box12112_27_gram614_checked

def box12112_27_gram600 : Tree 12 := .split 1 0x7283 3 6 (-2997340023963) box12112_27_gram601 box12112_27_gram610
private theorem box12112_27_gram600_checked : box12112_27_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram599_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram600_run box12112_27_gram600_left_eq box12112_27_gram600_right_eq box12112_27_gram601_checked box12112_27_gram610_checked

private def box12112_27_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram599_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_27_gram625_run0 : Option (Grid 12) := box12112_27_gram625_run0Rows.map Grid.ofRows
private theorem box12112_27_gram625_run0_eq : (box12112_27_gram599_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_27_gram625_run0 := by decide +kernel

private theorem box12112_27_gram625_run : box12112_27_gram599_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_27_gram625_run0 :=
  box12112_27_gram625_run0_eq

def box12112_27_gram625 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_27_gram625_checked : box12112_27_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram599_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram625_run (by decide +kernel)

def box12112_27_gram599 : Tree 12 := .split 1 0x6032 2 8 (-73412560012547) box12112_27_gram600 box12112_27_gram625
private theorem box12112_27_gram599_checked : box12112_27_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram591_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram599_run box12112_27_gram599_left_eq box12112_27_gram599_right_eq box12112_27_gram600_checked box12112_27_gram625_checked

def box12112_27_gram591 : Tree 12 := .split 13 0x3210213032102130421032102130321021303210213032102130 3 6 (-26525512361762) box12112_27_gram592 box12112_27_gram599
theorem box12112_27_gram591_checked : box12112_27_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram373_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram591_run box12112_27_gram591_left_eq box12112_27_gram591_right_eq box12112_27_gram592_checked box12112_27_gram599_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
