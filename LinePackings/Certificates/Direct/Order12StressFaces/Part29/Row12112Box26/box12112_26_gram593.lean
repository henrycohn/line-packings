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
private def box12112_26_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram381_right.bind (run row12112Orientation.signs 13 0x3210213042103210213032102130321021303210213032102130))).map Grid.toRows)
private def box12112_26_gram593_run0 : Option (Grid 12) := box12112_26_gram593_run0Rows.map Grid.ofRows
private theorem box12112_26_gram593_run0_eq : (box12112_26_gram381_right.bind (run row12112Orientation.signs 13 0x3210213042103210213032102130321021303210213032102130)) = box12112_26_gram593_run0 := by decide +kernel

private theorem box12112_26_gram593_run : box12112_26_gram381_right.bind (run row12112Orientation.signs 13 0x3210213042103210213032102130321021303210213032102130) = box12112_26_gram593_run0 :=
  box12112_26_gram593_run0_eq

private def box12112_26_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram593_run0 0 0 3 6 (-27009110758991) false).map Grid.toRows)
private def box12112_26_gram593_left : Option (Grid 12) := box12112_26_gram593_leftRows.map Grid.ofRows
private theorem box12112_26_gram593_left_eq : splitChild? row12112Orientation.signs box12112_26_gram593_run0 0 0 3 6 (-27009110758991) false = box12112_26_gram593_left := by decide +kernel

private def box12112_26_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram593_run0 0 0 3 6 (-27009110758991) true).map Grid.toRows)
private def box12112_26_gram593_right : Option (Grid 12) := box12112_26_gram593_rightRows.map Grid.ofRows
private theorem box12112_26_gram593_right_eq : splitChild? row12112Orientation.signs box12112_26_gram593_run0 0 0 3 6 (-27009110758991) true = box12112_26_gram593_right := by decide +kernel

private theorem box12112_26_gram594_run : box12112_26_gram593_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram593_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram593_left

private def box12112_26_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram593_left 0 0 2 8 (-72955536047273) false).map Grid.toRows)
private def box12112_26_gram594_left : Option (Grid 12) := box12112_26_gram594_leftRows.map Grid.ofRows
private theorem box12112_26_gram594_left_eq : splitChild? row12112Orientation.signs box12112_26_gram593_left 0 0 2 8 (-72955536047273) false = box12112_26_gram594_left := by decide +kernel

private def box12112_26_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram593_left 0 0 2 8 (-72955536047273) true).map Grid.toRows)
private def box12112_26_gram594_right : Option (Grid 12) := box12112_26_gram594_rightRows.map Grid.ofRows
private theorem box12112_26_gram594_right_eq : splitChild? row12112Orientation.signs box12112_26_gram593_left 0 0 2 8 (-72955536047273) true = box12112_26_gram594_right := by decide +kernel

private def box12112_26_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram594_left.bind (run row12112Orientation.signs 4 0x9271728386328132))).map Grid.toRows)
private def box12112_26_gram595_run0 : Option (Grid 12) := box12112_26_gram595_run0Rows.map Grid.ofRows
private theorem box12112_26_gram595_run0_eq : (box12112_26_gram594_left.bind (run row12112Orientation.signs 4 0x9271728386328132)) = box12112_26_gram595_run0 := by decide +kernel

private theorem box12112_26_gram595_run : box12112_26_gram594_left.bind (run row12112Orientation.signs 4 0x9271728386328132) = box12112_26_gram595_run0 :=
  box12112_26_gram595_run0_eq

private def box12112_26_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram595_run0 0 0 3 6 (-50567207310145) false).map Grid.toRows)
private def box12112_26_gram595_left : Option (Grid 12) := box12112_26_gram595_leftRows.map Grid.ofRows
private theorem box12112_26_gram595_left_eq : splitChild? row12112Orientation.signs box12112_26_gram595_run0 0 0 3 6 (-50567207310145) false = box12112_26_gram595_left := by decide +kernel

private def box12112_26_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram595_run0 0 0 3 6 (-50567207310145) true).map Grid.toRows)
private def box12112_26_gram595_right : Option (Grid 12) := box12112_26_gram595_rightRows.map Grid.ofRows
private theorem box12112_26_gram595_right_eq : splitChild? row12112Orientation.signs box12112_26_gram595_run0 0 0 3 6 (-50567207310145) true = box12112_26_gram595_right := by decide +kernel

private def box12112_26_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram595_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_26_gram596_run0 : Option (Grid 12) := box12112_26_gram596_run0Rows.map Grid.ofRows
private theorem box12112_26_gram596_run0_eq : (box12112_26_gram595_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_26_gram596_run0 := by decide +kernel

private theorem box12112_26_gram596_run : box12112_26_gram595_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_26_gram596_run0 :=
  box12112_26_gram596_run0_eq

def box12112_26_gram596 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_26_gram596_checked : box12112_26_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram595_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram596_run (by decide +kernel)

private def box12112_26_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram595_right.bind (run row12112Orientation.signs 7 0x9362927191838673726393626532))).map Grid.toRows)
private def box12112_26_gram597_run0 : Option (Grid 12) := box12112_26_gram597_run0Rows.map Grid.ofRows
private theorem box12112_26_gram597_run0_eq : (box12112_26_gram595_right.bind (run row12112Orientation.signs 7 0x9362927191838673726393626532)) = box12112_26_gram597_run0 := by decide +kernel

private theorem box12112_26_gram597_run : box12112_26_gram595_right.bind (run row12112Orientation.signs 7 0x9362927191838673726393626532) = box12112_26_gram597_run0 :=
  box12112_26_gram597_run0_eq

private def box12112_26_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram597_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram597_left : Option (Grid 12) := box12112_26_gram597_leftRows.map Grid.ofRows
private theorem box12112_26_gram597_left_eq : splitChild? row12112Orientation.signs box12112_26_gram597_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram597_left := by decide +kernel

private def box12112_26_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram597_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram597_right : Option (Grid 12) := box12112_26_gram597_rightRows.map Grid.ofRows
private theorem box12112_26_gram597_right_eq : splitChild? row12112Orientation.signs box12112_26_gram597_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram597_right := by decide +kernel

private def box12112_26_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram597_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_26_gram598_run0 : Option (Grid 12) := box12112_26_gram598_run0Rows.map Grid.ofRows
private theorem box12112_26_gram598_run0_eq : (box12112_26_gram597_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_26_gram598_run0 := by decide +kernel

private theorem box12112_26_gram598_run : box12112_26_gram597_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_26_gram598_run0 :=
  box12112_26_gram598_run0_eq

def box12112_26_gram598 : Tree 12 := .close 2 0x82968632
private theorem box12112_26_gram598_checked : box12112_26_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram597_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram598_run (by decide +kernel)

private def box12112_26_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram597_right.bind (run row12112Orientation.signs 25 0x8296928595829562863292718296928672839182863281329271829691829271918381739362713292719286728391838132))).map Grid.toRows)
private def box12112_26_gram599_run0 : Option (Grid 12) := box12112_26_gram599_run0Rows.map Grid.ofRows
private theorem box12112_26_gram599_run0_eq : (box12112_26_gram597_right.bind (run row12112Orientation.signs 25 0x8296928595829562863292718296928672839182863281329271829691829271918381739362713292719286728391838132)) = box12112_26_gram599_run0 := by decide +kernel

private theorem box12112_26_gram599_run : box12112_26_gram597_right.bind (run row12112Orientation.signs 25 0x8296928595829562863292718296928672839182863281329271829691829271918381739362713292719286728391838132) = box12112_26_gram599_run0 :=
  box12112_26_gram599_run0_eq

def box12112_26_gram599 : Tree 12 := .close 25 0x8296928595829562863292718296928672839182863281329271829691829271918381739362713292719286728391838132
private theorem box12112_26_gram599_checked : box12112_26_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram597_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram599_run (by decide +kernel)

def box12112_26_gram597 : Tree 12 := .split 7 0x9362927191838673726393626532 2 8 (-95592158019745) box12112_26_gram598 box12112_26_gram599
private theorem box12112_26_gram597_checked : box12112_26_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram595_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram597_run box12112_26_gram597_left_eq box12112_26_gram597_right_eq box12112_26_gram598_checked box12112_26_gram599_checked

def box12112_26_gram595 : Tree 12 := .split 4 0x9271728386328132 3 6 (-50567207310145) box12112_26_gram596 box12112_26_gram597
private theorem box12112_26_gram595_checked : box12112_26_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram594_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram595_run box12112_26_gram595_left_eq box12112_26_gram595_right_eq box12112_26_gram596_checked box12112_26_gram597_checked

private def box12112_26_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram594_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_26_gram600_run0 : Option (Grid 12) := box12112_26_gram600_run0Rows.map Grid.ofRows
private theorem box12112_26_gram600_run0_eq : (box12112_26_gram594_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_26_gram600_run0 := by decide +kernel

private theorem box12112_26_gram600_run : box12112_26_gram594_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_26_gram600_run0 :=
  box12112_26_gram600_run0_eq

def box12112_26_gram600 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_26_gram600_checked : box12112_26_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram594_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram600_run (by decide +kernel)

def box12112_26_gram594 : Tree 12 := .split 0 0x0 2 8 (-72955536047273) box12112_26_gram595 box12112_26_gram600
private theorem box12112_26_gram594_checked : box12112_26_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram593_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram594_run box12112_26_gram594_left_eq box12112_26_gram594_right_eq box12112_26_gram595_checked box12112_26_gram600_checked

private def box12112_26_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram593_right.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_26_gram601_run0 : Option (Grid 12) := box12112_26_gram601_run0Rows.map Grid.ofRows
private theorem box12112_26_gram601_run0_eq : (box12112_26_gram593_right.bind (run row12112Orientation.signs 1 0x6032)) = box12112_26_gram601_run0 := by decide +kernel

private theorem box12112_26_gram601_run : box12112_26_gram593_right.bind (run row12112Orientation.signs 1 0x6032) = box12112_26_gram601_run0 :=
  box12112_26_gram601_run0_eq

private def box12112_26_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram601_run0 0 0 2 8 (-72955536047273) false).map Grid.toRows)
private def box12112_26_gram601_left : Option (Grid 12) := box12112_26_gram601_leftRows.map Grid.ofRows
private theorem box12112_26_gram601_left_eq : splitChild? row12112Orientation.signs box12112_26_gram601_run0 0 0 2 8 (-72955536047273) false = box12112_26_gram601_left := by decide +kernel

private def box12112_26_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram601_run0 0 0 2 8 (-72955536047273) true).map Grid.toRows)
private def box12112_26_gram601_right : Option (Grid 12) := box12112_26_gram601_rightRows.map Grid.ofRows
private theorem box12112_26_gram601_right_eq : splitChild? row12112Orientation.signs box12112_26_gram601_run0 0 0 2 8 (-72955536047273) true = box12112_26_gram601_right := by decide +kernel

private def box12112_26_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram601_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_26_gram602_run0 : Option (Grid 12) := box12112_26_gram602_run0Rows.map Grid.ofRows
private theorem box12112_26_gram602_run0_eq : (box12112_26_gram601_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_26_gram602_run0 := by decide +kernel

private theorem box12112_26_gram602_run : box12112_26_gram601_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_26_gram602_run0 :=
  box12112_26_gram602_run0_eq

private def box12112_26_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram602_run0 0 0 3 6 (-3451014207837) false).map Grid.toRows)
private def box12112_26_gram602_left : Option (Grid 12) := box12112_26_gram602_leftRows.map Grid.ofRows
private theorem box12112_26_gram602_left_eq : splitChild? row12112Orientation.signs box12112_26_gram602_run0 0 0 3 6 (-3451014207837) false = box12112_26_gram602_left := by decide +kernel

private def box12112_26_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram602_run0 0 0 3 6 (-3451014207837) true).map Grid.toRows)
private def box12112_26_gram602_right : Option (Grid 12) := box12112_26_gram602_rightRows.map Grid.ofRows
private theorem box12112_26_gram602_right_eq : splitChild? row12112Orientation.signs box12112_26_gram602_run0 0 0 3 6 (-3451014207837) true = box12112_26_gram602_right := by decide +kernel

private def box12112_26_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram602_left.bind (run row12112Orientation.signs 5 0x93629271867372636532))).map Grid.toRows)
private def box12112_26_gram603_run0 : Option (Grid 12) := box12112_26_gram603_run0Rows.map Grid.ofRows
private theorem box12112_26_gram603_run0_eq : (box12112_26_gram602_left.bind (run row12112Orientation.signs 5 0x93629271867372636532)) = box12112_26_gram603_run0 := by decide +kernel

private theorem box12112_26_gram603_run : box12112_26_gram602_left.bind (run row12112Orientation.signs 5 0x93629271867372636532) = box12112_26_gram603_run0 :=
  box12112_26_gram603_run0_eq

private def box12112_26_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram603_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram603_left : Option (Grid 12) := box12112_26_gram603_leftRows.map Grid.ofRows
private theorem box12112_26_gram603_left_eq : splitChild? row12112Orientation.signs box12112_26_gram603_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram603_left := by decide +kernel

private def box12112_26_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram603_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram603_right : Option (Grid 12) := box12112_26_gram603_rightRows.map Grid.ofRows
private theorem box12112_26_gram603_right_eq : splitChild? row12112Orientation.signs box12112_26_gram603_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram603_right := by decide +kernel

private def box12112_26_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram603_left.bind (run row12112Orientation.signs 10 0x9286928586929562927192867283918386328132))).map Grid.toRows)
private def box12112_26_gram604_run0 : Option (Grid 12) := box12112_26_gram604_run0Rows.map Grid.ofRows
private theorem box12112_26_gram604_run0_eq : (box12112_26_gram603_left.bind (run row12112Orientation.signs 10 0x9286928586929562927192867283918386328132)) = box12112_26_gram604_run0 := by decide +kernel

private theorem box12112_26_gram604_run : box12112_26_gram603_left.bind (run row12112Orientation.signs 10 0x9286928586929562927192867283918386328132) = box12112_26_gram604_run0 :=
  box12112_26_gram604_run0_eq

def box12112_26_gram604 : Tree 12 := .close 10 0x9286928586929562927192867283918386328132
private theorem box12112_26_gram604_checked : box12112_26_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram603_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram604_run (by decide +kernel)

private def box12112_26_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram603_right.bind (run row12112Orientation.signs 1 0x8132))).map Grid.toRows)
private def box12112_26_gram605_run0 : Option (Grid 12) := box12112_26_gram605_run0Rows.map Grid.ofRows
private theorem box12112_26_gram605_run0_eq : (box12112_26_gram603_right.bind (run row12112Orientation.signs 1 0x8132)) = box12112_26_gram605_run0 := by decide +kernel

private theorem box12112_26_gram605_run : box12112_26_gram603_right.bind (run row12112Orientation.signs 1 0x8132) = box12112_26_gram605_run0 :=
  box12112_26_gram605_run0_eq

private def box12112_26_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram605_run0 0 0 3 6 (-15230062483414) false).map Grid.toRows)
private def box12112_26_gram605_left : Option (Grid 12) := box12112_26_gram605_leftRows.map Grid.ofRows
private theorem box12112_26_gram605_left_eq : splitChild? row12112Orientation.signs box12112_26_gram605_run0 0 0 3 6 (-15230062483414) false = box12112_26_gram605_left := by decide +kernel

private def box12112_26_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram605_run0 0 0 3 6 (-15230062483414) true).map Grid.toRows)
private def box12112_26_gram605_right : Option (Grid 12) := box12112_26_gram605_rightRows.map Grid.ofRows
private theorem box12112_26_gram605_right_eq : splitChild? row12112Orientation.signs box12112_26_gram605_run0 0 0 3 6 (-15230062483414) true = box12112_26_gram605_right := by decide +kernel

private def box12112_26_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram605_left.bind (run row12112Orientation.signs 2 0x93626130))).map Grid.toRows)
private def box12112_26_gram606_run0 : Option (Grid 12) := box12112_26_gram606_run0Rows.map Grid.ofRows
private theorem box12112_26_gram606_run0_eq : (box12112_26_gram605_left.bind (run row12112Orientation.signs 2 0x93626130)) = box12112_26_gram606_run0 := by decide +kernel

private theorem box12112_26_gram606_run : box12112_26_gram605_left.bind (run row12112Orientation.signs 2 0x93626130) = box12112_26_gram606_run0 :=
  box12112_26_gram606_run0_eq

private def box12112_26_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram606_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram606_left : Option (Grid 12) := box12112_26_gram606_leftRows.map Grid.ofRows
private theorem box12112_26_gram606_left_eq : splitChild? row12112Orientation.signs box12112_26_gram606_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram606_left := by decide +kernel

private def box12112_26_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram606_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram606_right : Option (Grid 12) := box12112_26_gram606_rightRows.map Grid.ofRows
private theorem box12112_26_gram606_right_eq : splitChild? row12112Orientation.signs box12112_26_gram606_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram606_right := by decide +kernel

private def box12112_26_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram606_left.bind (run row12112Orientation.signs 7 0x8296928686329271728391838132))).map Grid.toRows)
private def box12112_26_gram607_run0 : Option (Grid 12) := box12112_26_gram607_run0Rows.map Grid.ofRows
private theorem box12112_26_gram607_run0_eq : (box12112_26_gram606_left.bind (run row12112Orientation.signs 7 0x8296928686329271728391838132)) = box12112_26_gram607_run0 := by decide +kernel

private theorem box12112_26_gram607_run : box12112_26_gram606_left.bind (run row12112Orientation.signs 7 0x8296928686329271728391838132) = box12112_26_gram607_run0 :=
  box12112_26_gram607_run0_eq

def box12112_26_gram607 : Tree 12 := .close 7 0x8296928686329271728391838132
private theorem box12112_26_gram607_checked : box12112_26_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram606_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram607_run (by decide +kernel)

private def box12112_26_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram606_right.bind (run row12112Orientation.signs 13 0x6194648384534321431086739182763240214285728353828132))).map Grid.toRows)
private def box12112_26_gram608_run0 : Option (Grid 12) := box12112_26_gram608_run0Rows.map Grid.ofRows
private theorem box12112_26_gram608_run0_eq : (box12112_26_gram606_right.bind (run row12112Orientation.signs 13 0x6194648384534321431086739182763240214285728353828132)) = box12112_26_gram608_run0 := by decide +kernel

private theorem box12112_26_gram608_run : box12112_26_gram606_right.bind (run row12112Orientation.signs 13 0x6194648384534321431086739182763240214285728353828132) = box12112_26_gram608_run0 :=
  box12112_26_gram608_run0_eq

def box12112_26_gram608 : Tree 12 := .close 13 0x6194648384534321431086739182763240214285728353828132
private theorem box12112_26_gram608_checked : box12112_26_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram606_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram608_run (by decide +kernel)

def box12112_26_gram606 : Tree 12 := .split 2 0x93626130 2 8 (-84273847033509) box12112_26_gram607 box12112_26_gram608
private theorem box12112_26_gram606_checked : box12112_26_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram605_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram606_run box12112_26_gram606_left_eq box12112_26_gram606_right_eq box12112_26_gram607_checked box12112_26_gram608_checked

private def box12112_26_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram605_right.bind (run row12112Orientation.signs 6 0x936292716130918386736032))).map Grid.toRows)
private def box12112_26_gram609_run0 : Option (Grid 12) := box12112_26_gram609_run0Rows.map Grid.ofRows
private theorem box12112_26_gram609_run0_eq : (box12112_26_gram605_right.bind (run row12112Orientation.signs 6 0x936292716130918386736032)) = box12112_26_gram609_run0 := by decide +kernel

private theorem box12112_26_gram609_run : box12112_26_gram605_right.bind (run row12112Orientation.signs 6 0x936292716130918386736032) = box12112_26_gram609_run0 :=
  box12112_26_gram609_run0_eq

private def box12112_26_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram609_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram609_left : Option (Grid 12) := box12112_26_gram609_leftRows.map Grid.ofRows
private theorem box12112_26_gram609_left_eq : splitChild? row12112Orientation.signs box12112_26_gram609_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram609_left := by decide +kernel

private def box12112_26_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram609_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram609_right : Option (Grid 12) := box12112_26_gram609_rightRows.map Grid.ofRows
private theorem box12112_26_gram609_right_eq : splitChild? row12112Orientation.signs box12112_26_gram609_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram609_right := by decide +kernel

private def box12112_26_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram609_left.bind (run row12112Orientation.signs 31 0x8192813292719286918371838163869293829362927192869183718381639362927186909071903191837063938293629271928676837283918386328132))).map Grid.toRows)
private def box12112_26_gram610_run0 : Option (Grid 12) := box12112_26_gram610_run0Rows.map Grid.ofRows
private theorem box12112_26_gram610_run0_eq : (box12112_26_gram609_left.bind (run row12112Orientation.signs 31 0x8192813292719286918371838163869293829362927192869183718381639362927186909071903191837063938293629271928676837283918386328132)) = box12112_26_gram610_run0 := by decide +kernel

private theorem box12112_26_gram610_run : box12112_26_gram609_left.bind (run row12112Orientation.signs 31 0x8192813292719286918371838163869293829362927192869183718381639362927186909071903191837063938293629271928676837283918386328132) = box12112_26_gram610_run0 :=
  box12112_26_gram610_run0_eq

def box12112_26_gram610 : Tree 12 := .close 31 0x8192813292719286918371838163869293829362927192869183718381639362927186909071903191837063938293629271928676837283918386328132
private theorem box12112_26_gram610_checked : box12112_26_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram609_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram610_run (by decide +kernel)

private def box12112_26_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram609_right.bind (run row12112Orientation.signs 12 0x619464838453432143108652653240214285538291828132))).map Grid.toRows)
private def box12112_26_gram611_run0 : Option (Grid 12) := box12112_26_gram611_run0Rows.map Grid.ofRows
private theorem box12112_26_gram611_run0_eq : (box12112_26_gram609_right.bind (run row12112Orientation.signs 12 0x619464838453432143108652653240214285538291828132)) = box12112_26_gram611_run0 := by decide +kernel

private theorem box12112_26_gram611_run : box12112_26_gram609_right.bind (run row12112Orientation.signs 12 0x619464838453432143108652653240214285538291828132) = box12112_26_gram611_run0 :=
  box12112_26_gram611_run0_eq

def box12112_26_gram611 : Tree 12 := .close 12 0x619464838453432143108652653240214285538291828132
private theorem box12112_26_gram611_checked : box12112_26_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram609_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram611_run (by decide +kernel)

def box12112_26_gram609 : Tree 12 := .split 6 0x936292716130918386736032 2 8 (-84273847033509) box12112_26_gram610 box12112_26_gram611
private theorem box12112_26_gram609_checked : box12112_26_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram605_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram609_run box12112_26_gram609_left_eq box12112_26_gram609_right_eq box12112_26_gram610_checked box12112_26_gram611_checked

def box12112_26_gram605 : Tree 12 := .split 1 0x8132 3 6 (-15230062483414) box12112_26_gram606 box12112_26_gram609
private theorem box12112_26_gram605_checked : box12112_26_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram603_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram605_run box12112_26_gram605_left_eq box12112_26_gram605_right_eq box12112_26_gram606_checked box12112_26_gram609_checked

def box12112_26_gram603 : Tree 12 := .split 5 0x93629271867372636532 2 8 (-95592158019745) box12112_26_gram604 box12112_26_gram605
private theorem box12112_26_gram603_checked : box12112_26_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram602_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram603_run box12112_26_gram603_left_eq box12112_26_gram603_right_eq box12112_26_gram604_checked box12112_26_gram605_checked

private def box12112_26_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram602_right.bind (run row12112Orientation.signs 9 0x425151325032726350635162653261326130))).map Grid.toRows)
private def box12112_26_gram612_run0 : Option (Grid 12) := box12112_26_gram612_run0Rows.map Grid.ofRows
private theorem box12112_26_gram612_run0_eq : (box12112_26_gram602_right.bind (run row12112Orientation.signs 9 0x425151325032726350635162653261326130)) = box12112_26_gram612_run0 := by decide +kernel

private theorem box12112_26_gram612_run : box12112_26_gram602_right.bind (run row12112Orientation.signs 9 0x425151325032726350635162653261326130) = box12112_26_gram612_run0 :=
  box12112_26_gram612_run0_eq

private def box12112_26_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram612_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram612_left : Option (Grid 12) := box12112_26_gram612_leftRows.map Grid.ofRows
private theorem box12112_26_gram612_left_eq : splitChild? row12112Orientation.signs box12112_26_gram612_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram612_left := by decide +kernel

private def box12112_26_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram612_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram612_right : Option (Grid 12) := box12112_26_gram612_rightRows.map Grid.ofRows
private theorem box12112_26_gram612_right_eq : splitChild? row12112Orientation.signs box12112_26_gram612_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram612_right := by decide +kernel

private def box12112_26_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram612_left.bind (run row12112Orientation.signs 9 0x927190319183936276329271728386328132))).map Grid.toRows)
private def box12112_26_gram613_run0 : Option (Grid 12) := box12112_26_gram613_run0Rows.map Grid.ofRows
private theorem box12112_26_gram613_run0_eq : (box12112_26_gram612_left.bind (run row12112Orientation.signs 9 0x927190319183936276329271728386328132)) = box12112_26_gram613_run0 := by decide +kernel

private theorem box12112_26_gram613_run : box12112_26_gram612_left.bind (run row12112Orientation.signs 9 0x927190319183936276329271728386328132) = box12112_26_gram613_run0 :=
  box12112_26_gram613_run0_eq

private def box12112_26_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram613_run0 0 0 3 6 (8328034067740) false).map Grid.toRows)
private def box12112_26_gram613_left : Option (Grid 12) := box12112_26_gram613_leftRows.map Grid.ofRows
private theorem box12112_26_gram613_left_eq : splitChild? row12112Orientation.signs box12112_26_gram613_run0 0 0 3 6 (8328034067740) false = box12112_26_gram613_left := by decide +kernel

private def box12112_26_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram613_run0 0 0 3 6 (8328034067740) true).map Grid.toRows)
private def box12112_26_gram613_right : Option (Grid 12) := box12112_26_gram613_rightRows.map Grid.ofRows
private theorem box12112_26_gram613_right_eq : splitChild? row12112Orientation.signs box12112_26_gram613_run0 0 0 3 6 (8328034067740) true = box12112_26_gram613_right := by decide +kernel

private def box12112_26_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram613_left.bind (run row12112Orientation.signs 6 0x986286328296928686738632))).map Grid.toRows)
private def box12112_26_gram614_run0 : Option (Grid 12) := box12112_26_gram614_run0Rows.map Grid.ofRows
private theorem box12112_26_gram614_run0_eq : (box12112_26_gram613_left.bind (run row12112Orientation.signs 6 0x986286328296928686738632)) = box12112_26_gram614_run0 := by decide +kernel

private theorem box12112_26_gram614_run : box12112_26_gram613_left.bind (run row12112Orientation.signs 6 0x986286328296928686738632) = box12112_26_gram614_run0 :=
  box12112_26_gram614_run0_eq

def box12112_26_gram614 : Tree 12 := .close 6 0x986286328296928686738632
private theorem box12112_26_gram614_checked : box12112_26_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram613_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram614_run (by decide +kernel)

private def box12112_26_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram613_right.bind (run row12112Orientation.signs 32 0x864186908490643081306130609880969086806390524031432186909586928680636582956243919271907190318690918390639362928690718690906370639071768391838673706393626032))).map Grid.toRows)
private def box12112_26_gram615_run0 : Option (Grid 12) := box12112_26_gram615_run0Rows.map Grid.ofRows
private theorem box12112_26_gram615_run0_eq : (box12112_26_gram613_right.bind (run row12112Orientation.signs 32 0x864186908490643081306130609880969086806390524031432186909586928680636582956243919271907190318690918390639362928690718690906370639071768391838673706393626032)) = box12112_26_gram615_run0 := by decide +kernel

private def box12112_26_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram615_run0.bind (run row12112Orientation.signs 7 0x8641869084906430813061306098))).map Grid.toRows)
private def box12112_26_gram615_run32 : Option (Grid 12) := box12112_26_gram615_run32Rows.map Grid.ofRows
private theorem box12112_26_gram615_run32_eq : (box12112_26_gram615_run0.bind (run row12112Orientation.signs 7 0x8641869084906430813061306098)) = box12112_26_gram615_run32 := by decide +kernel

private theorem box12112_26_gram615_run : box12112_26_gram613_right.bind (run row12112Orientation.signs 39 0x864186908490643081306130609880969086806390524031432186909586928680636582956243919271907190318690918390639362928690718690906370639071768391838673706393626032) = box12112_26_gram615_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x864186908490643081306130609880969086806390524031432186909586928680636582956243919271907190318690918390639362928690718690906370639071768391838673706393626032 box12112_26_gram615_run0_eq (box12112_26_gram615_run32_eq)

def box12112_26_gram615 : Tree 12 := .close 39 0x864186908490643081306130609880969086806390524031432186909586928680636582956243919271907190318690918390639362928690718690906370639071768391838673706393626032
private theorem box12112_26_gram615_checked : box12112_26_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram613_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram615_run (by decide +kernel)

def box12112_26_gram613 : Tree 12 := .split 9 0x927190319183936276329271728386328132 3 6 (8328034067740) box12112_26_gram614 box12112_26_gram615
private theorem box12112_26_gram613_checked : box12112_26_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram612_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram613_run box12112_26_gram613_left_eq box12112_26_gram613_right_eq box12112_26_gram614_checked box12112_26_gram615_checked

private def box12112_26_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram612_right.bind (run row12112Orientation.signs 3 0x927142858132))).map Grid.toRows)
private def box12112_26_gram616_run0 : Option (Grid 12) := box12112_26_gram616_run0Rows.map Grid.ofRows
private theorem box12112_26_gram616_run0_eq : (box12112_26_gram612_right.bind (run row12112Orientation.signs 3 0x927142858132)) = box12112_26_gram616_run0 := by decide +kernel

private theorem box12112_26_gram616_run : box12112_26_gram612_right.bind (run row12112Orientation.signs 3 0x927142858132) = box12112_26_gram616_run0 :=
  box12112_26_gram616_run0_eq

private def box12112_26_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram616_run0 0 0 3 6 (8328034067740) false).map Grid.toRows)
private def box12112_26_gram616_left : Option (Grid 12) := box12112_26_gram616_leftRows.map Grid.ofRows
private theorem box12112_26_gram616_left_eq : splitChild? row12112Orientation.signs box12112_26_gram616_run0 0 0 3 6 (8328034067740) false = box12112_26_gram616_left := by decide +kernel

private def box12112_26_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram616_run0 0 0 3 6 (8328034067740) true).map Grid.toRows)
private def box12112_26_gram616_right : Option (Grid 12) := box12112_26_gram616_rightRows.map Grid.ofRows
private theorem box12112_26_gram616_right_eq : splitChild? row12112Orientation.signs box12112_26_gram616_run0 0 0 3 6 (8328034067740) true = box12112_26_gram616_right := by decide +kernel

private def box12112_26_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram616_left.bind (run row12112Orientation.signs 12 0x907190219063706393629271768391838673936286326032))).map Grid.toRows)
private def box12112_26_gram617_run0 : Option (Grid 12) := box12112_26_gram617_run0Rows.map Grid.ofRows
private theorem box12112_26_gram617_run0_eq : (box12112_26_gram616_left.bind (run row12112Orientation.signs 12 0x907190219063706393629271768391838673936286326032)) = box12112_26_gram617_run0 := by decide +kernel

private theorem box12112_26_gram617_run : box12112_26_gram616_left.bind (run row12112Orientation.signs 12 0x907190219063706393629271768391838673936286326032) = box12112_26_gram617_run0 :=
  box12112_26_gram617_run0_eq

private def box12112_26_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram617_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram617_left : Option (Grid 12) := box12112_26_gram617_leftRows.map Grid.ofRows
private theorem box12112_26_gram617_left_eq : splitChild? row12112Orientation.signs box12112_26_gram617_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram617_left := by decide +kernel

private def box12112_26_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram617_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram617_right : Option (Grid 12) := box12112_26_gram617_rightRows.map Grid.ofRows
private theorem box12112_26_gram617_right_eq : splitChild? row12112Orientation.signs box12112_26_gram617_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram617_right := by decide +kernel

private def box12112_26_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram617_left.bind (run row12112Orientation.signs 3 0x928672838632))).map Grid.toRows)
private def box12112_26_gram618_run0 : Option (Grid 12) := box12112_26_gram618_run0Rows.map Grid.ofRows
private theorem box12112_26_gram618_run0_eq : (box12112_26_gram617_left.bind (run row12112Orientation.signs 3 0x928672838632)) = box12112_26_gram618_run0 := by decide +kernel

private theorem box12112_26_gram618_run : box12112_26_gram617_left.bind (run row12112Orientation.signs 3 0x928672838632) = box12112_26_gram618_run0 :=
  box12112_26_gram618_run0_eq

private def box12112_26_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram618_run0 0 0 2 3 (97657339388466) false).map Grid.toRows)
private def box12112_26_gram618_left : Option (Grid 12) := box12112_26_gram618_leftRows.map Grid.ofRows
private theorem box12112_26_gram618_left_eq : splitChild? row12112Orientation.signs box12112_26_gram618_run0 0 0 2 3 (97657339388466) false = box12112_26_gram618_left := by decide +kernel

private def box12112_26_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram618_run0 0 0 2 3 (97657339388466) true).map Grid.toRows)
private def box12112_26_gram618_right : Option (Grid 12) := box12112_26_gram618_rightRows.map Grid.ofRows
private theorem box12112_26_gram618_right_eq : splitChild? row12112Orientation.signs box12112_26_gram618_run0 0 0 2 3 (97657339388466) true = box12112_26_gram618_right := by decide +kernel

private def box12112_26_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram618_left.bind (run row12112Orientation.signs 13 0x6194648391838453863243218690431042106132803240212130))).map Grid.toRows)
private def box12112_26_gram619_run0 : Option (Grid 12) := box12112_26_gram619_run0Rows.map Grid.ofRows
private theorem box12112_26_gram619_run0_eq : (box12112_26_gram618_left.bind (run row12112Orientation.signs 13 0x6194648391838453863243218690431042106132803240212130)) = box12112_26_gram619_run0 := by decide +kernel

private theorem box12112_26_gram619_run : box12112_26_gram618_left.bind (run row12112Orientation.signs 13 0x6194648391838453863243218690431042106132803240212130) = box12112_26_gram619_run0 :=
  box12112_26_gram619_run0_eq

def box12112_26_gram619 : Tree 12 := .close 13 0x6194648391838453863243218690431042106132803240212130
private theorem box12112_26_gram619_checked : box12112_26_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram618_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram619_run (by decide +kernel)

private def box12112_26_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram618_right.bind (run row12112Orientation.signs 30 0x319881966194648391838163845393829362863264326132927143218690213043104210321092867283918390639362863281326032927140212130))).map Grid.toRows)
private def box12112_26_gram620_run0 : Option (Grid 12) := box12112_26_gram620_run0Rows.map Grid.ofRows
private theorem box12112_26_gram620_run0_eq : (box12112_26_gram618_right.bind (run row12112Orientation.signs 30 0x319881966194648391838163845393829362863264326132927143218690213043104210321092867283918390639362863281326032927140212130)) = box12112_26_gram620_run0 := by decide +kernel

private theorem box12112_26_gram620_run : box12112_26_gram618_right.bind (run row12112Orientation.signs 30 0x319881966194648391838163845393829362863264326132927143218690213043104210321092867283918390639362863281326032927140212130) = box12112_26_gram620_run0 :=
  box12112_26_gram620_run0_eq

def box12112_26_gram620 : Tree 12 := .close 30 0x319881966194648391838163845393829362863264326132927143218690213043104210321092867283918390639362863281326032927140212130
private theorem box12112_26_gram620_checked : box12112_26_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram618_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram620_run (by decide +kernel)

def box12112_26_gram618 : Tree 12 := .split 3 0x928672838632 2 3 (97657339388466) box12112_26_gram619 box12112_26_gram620
private theorem box12112_26_gram618_checked : box12112_26_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram617_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram618_run box12112_26_gram618_left_eq box12112_26_gram618_right_eq box12112_26_gram619_checked box12112_26_gram620_checked

private def box12112_26_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram617_right.bind (run row12112Orientation.signs 12 0x619464838453918243214310863240218690428581328032))).map Grid.toRows)
private def box12112_26_gram621_run0 : Option (Grid 12) := box12112_26_gram621_run0Rows.map Grid.ofRows
private theorem box12112_26_gram621_run0_eq : (box12112_26_gram617_right.bind (run row12112Orientation.signs 12 0x619464838453918243214310863240218690428581328032)) = box12112_26_gram621_run0 := by decide +kernel

private theorem box12112_26_gram621_run : box12112_26_gram617_right.bind (run row12112Orientation.signs 12 0x619464838453918243214310863240218690428581328032) = box12112_26_gram621_run0 :=
  box12112_26_gram621_run0_eq

def box12112_26_gram621 : Tree 12 := .close 12 0x619464838453918243214310863240218690428581328032
private theorem box12112_26_gram621_checked : box12112_26_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram617_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram621_run (by decide +kernel)

def box12112_26_gram617 : Tree 12 := .split 12 0x907190219063706393629271768391838673936286326032 2 8 (-84273847033509) box12112_26_gram618 box12112_26_gram621
private theorem box12112_26_gram617_checked : box12112_26_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram616_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram617_run box12112_26_gram617_left_eq box12112_26_gram617_right_eq box12112_26_gram618_checked box12112_26_gram621_checked

private def box12112_26_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram616_right.bind (run row12112Orientation.signs 4 0x9062865265326032))).map Grid.toRows)
private def box12112_26_gram622_run0 : Option (Grid 12) := box12112_26_gram622_run0Rows.map Grid.ofRows
private theorem box12112_26_gram622_run0_eq : (box12112_26_gram616_right.bind (run row12112Orientation.signs 4 0x9062865265326032)) = box12112_26_gram622_run0 := by decide +kernel

private theorem box12112_26_gram622_run : box12112_26_gram616_right.bind (run row12112Orientation.signs 4 0x9062865265326032) = box12112_26_gram622_run0 :=
  box12112_26_gram622_run0_eq

private def box12112_26_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram622_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram622_left : Option (Grid 12) := box12112_26_gram622_leftRows.map Grid.ofRows
private theorem box12112_26_gram622_left_eq : splitChild? row12112Orientation.signs box12112_26_gram622_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram622_left := by decide +kernel

private def box12112_26_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram622_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram622_right : Option (Grid 12) := box12112_26_gram622_rightRows.map Grid.ofRows
private theorem box12112_26_gram622_right_eq : splitChild? row12112Orientation.signs box12112_26_gram622_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram622_right := by decide +kernel

private def box12112_26_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram622_left.bind (run row12112Orientation.signs 9 0x907191837063936292717683728386328132))).map Grid.toRows)
private def box12112_26_gram623_run0 : Option (Grid 12) := box12112_26_gram623_run0Rows.map Grid.ofRows
private theorem box12112_26_gram623_run0_eq : (box12112_26_gram622_left.bind (run row12112Orientation.signs 9 0x907191837063936292717683728386328132)) = box12112_26_gram623_run0 := by decide +kernel

private theorem box12112_26_gram623_run : box12112_26_gram622_left.bind (run row12112Orientation.signs 9 0x907191837063936292717683728386328132) = box12112_26_gram623_run0 :=
  box12112_26_gram623_run0_eq

private def box12112_26_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram623_run0 0 0 2 3 (97657339388466) false).map Grid.toRows)
private def box12112_26_gram623_left : Option (Grid 12) := box12112_26_gram623_leftRows.map Grid.ofRows
private theorem box12112_26_gram623_left_eq : splitChild? row12112Orientation.signs box12112_26_gram623_run0 0 0 2 3 (97657339388466) false = box12112_26_gram623_left := by decide +kernel

private def box12112_26_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram623_run0 0 0 2 3 (97657339388466) true).map Grid.toRows)
private def box12112_26_gram623_right : Option (Grid 12) := box12112_26_gram623_rightRows.map Grid.ofRows
private theorem box12112_26_gram623_right_eq : splitChild? row12112Orientation.signs box12112_26_gram623_run0 0 0 2 3 (97657339388466) true = box12112_26_gram623_right := by decide +kernel

private def box12112_26_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram623_left.bind (run row12112Orientation.signs 12 0x619464838453863243218620431061328032603240212130))).map Grid.toRows)
private def box12112_26_gram624_run0 : Option (Grid 12) := box12112_26_gram624_run0Rows.map Grid.ofRows
private theorem box12112_26_gram624_run0_eq : (box12112_26_gram623_left.bind (run row12112Orientation.signs 12 0x619464838453863243218620431061328032603240212130)) = box12112_26_gram624_run0 := by decide +kernel

private theorem box12112_26_gram624_run : box12112_26_gram623_left.bind (run row12112Orientation.signs 12 0x619464838453863243218620431061328032603240212130) = box12112_26_gram624_run0 :=
  box12112_26_gram624_run0_eq

def box12112_26_gram624 : Tree 12 := .close 12 0x619464838453863243218620431061328032603240212130
private theorem box12112_26_gram624_checked : box12112_26_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram623_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram624_run (by decide +kernel)

private def box12112_26_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram623_right.bind (run row12112Orientation.signs 26 0x84638692924184214321423042969286648340638453863264324031432186902130431042103210906381326032927140212130))).map Grid.toRows)
private def box12112_26_gram625_run0 : Option (Grid 12) := box12112_26_gram625_run0Rows.map Grid.ofRows
private theorem box12112_26_gram625_run0_eq : (box12112_26_gram623_right.bind (run row12112Orientation.signs 26 0x84638692924184214321423042969286648340638453863264324031432186902130431042103210906381326032927140212130)) = box12112_26_gram625_run0 := by decide +kernel

private theorem box12112_26_gram625_run : box12112_26_gram623_right.bind (run row12112Orientation.signs 26 0x84638692924184214321423042969286648340638453863264324031432186902130431042103210906381326032927140212130) = box12112_26_gram625_run0 :=
  box12112_26_gram625_run0_eq

def box12112_26_gram625 : Tree 12 := .close 26 0x84638692924184214321423042969286648340638453863264324031432186902130431042103210906381326032927140212130
private theorem box12112_26_gram625_checked : box12112_26_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram623_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram625_run (by decide +kernel)

def box12112_26_gram623 : Tree 12 := .split 9 0x907191837063936292717683728386328132 2 3 (97657339388466) box12112_26_gram624 box12112_26_gram625
private theorem box12112_26_gram623_checked : box12112_26_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram622_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram623_run box12112_26_gram623_left_eq box12112_26_gram623_right_eq box12112_26_gram624_checked box12112_26_gram625_checked

private def box12112_26_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram622_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310867376324021428572838132))).map Grid.toRows)
private def box12112_26_gram626_run0 : Option (Grid 12) := box12112_26_gram626_run0Rows.map Grid.ofRows
private theorem box12112_26_gram626_run0_eq : (box12112_26_gram622_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310867376324021428572838132)) = box12112_26_gram626_run0 := by decide +kernel

private theorem box12112_26_gram626_run : box12112_26_gram622_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310867376324021428572838132) = box12112_26_gram626_run0 :=
  box12112_26_gram626_run0_eq

def box12112_26_gram626 : Tree 12 := .close 13 0x6194648384539182863243214310867376324021428572838132
private theorem box12112_26_gram626_checked : box12112_26_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram622_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram626_run (by decide +kernel)

def box12112_26_gram622 : Tree 12 := .split 4 0x9062865265326032 2 8 (-84273847033509) box12112_26_gram623 box12112_26_gram626
private theorem box12112_26_gram622_checked : box12112_26_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram616_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram622_run box12112_26_gram622_left_eq box12112_26_gram622_right_eq box12112_26_gram623_checked box12112_26_gram626_checked

def box12112_26_gram616 : Tree 12 := .split 3 0x927142858132 3 6 (8328034067740) box12112_26_gram617 box12112_26_gram622
private theorem box12112_26_gram616_checked : box12112_26_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram612_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram616_run box12112_26_gram616_left_eq box12112_26_gram616_right_eq box12112_26_gram617_checked box12112_26_gram622_checked

def box12112_26_gram612 : Tree 12 := .split 9 0x425151325032726350635162653261326130 2 8 (-95592158019745) box12112_26_gram613 box12112_26_gram616
private theorem box12112_26_gram612_checked : box12112_26_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram602_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram612_run box12112_26_gram612_left_eq box12112_26_gram612_right_eq box12112_26_gram613_checked box12112_26_gram616_checked

def box12112_26_gram602 : Tree 12 := .split 1 0x7283 3 6 (-3451014207837) box12112_26_gram603 box12112_26_gram612
private theorem box12112_26_gram602_checked : box12112_26_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram601_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram602_run box12112_26_gram602_left_eq box12112_26_gram602_right_eq box12112_26_gram603_checked box12112_26_gram612_checked

private def box12112_26_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram601_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_26_gram627_run0 : Option (Grid 12) := box12112_26_gram627_run0Rows.map Grid.ofRows
private theorem box12112_26_gram627_run0_eq : (box12112_26_gram601_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_26_gram627_run0 := by decide +kernel

private theorem box12112_26_gram627_run : box12112_26_gram601_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_26_gram627_run0 :=
  box12112_26_gram627_run0_eq

def box12112_26_gram627 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_26_gram627_checked : box12112_26_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram601_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram627_run (by decide +kernel)

def box12112_26_gram601 : Tree 12 := .split 1 0x6032 2 8 (-72955536047273) box12112_26_gram602 box12112_26_gram627
private theorem box12112_26_gram601_checked : box12112_26_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram593_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram601_run box12112_26_gram601_left_eq box12112_26_gram601_right_eq box12112_26_gram602_checked box12112_26_gram627_checked

def box12112_26_gram593 : Tree 12 := .split 13 0x3210213042103210213032102130321021303210213032102130 3 6 (-27009110758991) box12112_26_gram594 box12112_26_gram601
theorem box12112_26_gram593_checked : box12112_26_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram593_run box12112_26_gram593_left_eq box12112_26_gram593_right_eq box12112_26_gram594_checked box12112_26_gram601_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
