module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram561_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_28_gram595_run0 : Option (Grid 12) := box12112_28_gram595_run0Rows.map Grid.ofRows
private theorem box12112_28_gram595_run0_eq : (box12112_28_gram561_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram595_run0 := by decide +kernel

private theorem box12112_28_gram595_run : box12112_28_gram561_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram595_run0 :=
  box12112_28_gram595_run0_eq

private def box12112_28_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram595_run0 0 0 2 3 (76210373282339) false).map Grid.toRows)
private def box12112_28_gram595_left : Option (Grid 12) := box12112_28_gram595_leftRows.map Grid.ofRows
private theorem box12112_28_gram595_left_eq : splitChild? row12112Orientation.signs box12112_28_gram595_run0 0 0 2 3 (76210373282339) false = box12112_28_gram595_left := by decide +kernel

private def box12112_28_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram595_run0 0 0 2 3 (76210373282339) true).map Grid.toRows)
private def box12112_28_gram595_right : Option (Grid 12) := box12112_28_gram595_rightRows.map Grid.ofRows
private theorem box12112_28_gram595_right_eq : splitChild? row12112Orientation.signs box12112_28_gram595_run0 0 0 2 3 (76210373282339) true = box12112_28_gram595_right := by decide +kernel

private def box12112_28_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram595_left.bind (run row12112Orientation.signs 32 0x864184314321648043104210845343b240314310b387b26343b2b83242514031b387b873b26343b2b83251324251b387549695865386b873b263b83265325132b3875386b873b863b2636532b3875386b873b863b37265325386b2638063b372863265327283b263726381635382865265328132613260322130))).map Grid.toRows)
private def box12112_28_gram596_run0 : Option (Grid 12) := box12112_28_gram596_run0Rows.map Grid.ofRows
private theorem box12112_28_gram596_run0_eq : (box12112_28_gram595_left.bind (run row12112Orientation.signs 32 0x864184314321648043104210845343b240314310b387b26343b2b83242514031b387b873b26343b2b83251324251b387549695865386b873b263b83265325132b3875386b873b863b2636532b3875386b873b863b37265325386b2638063b372863265327283b263726381635382865265328132613260322130)) = box12112_28_gram596_run0 := by decide +kernel

private def box12112_28_gram596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram596_run0.bind (run row12112Orientation.signs 29 0x864184314321648043104210845343b240314310b387b26343b2b83242514031b387b873b26343b2b83251324251b387549695865386b873b263))).map Grid.toRows)
private def box12112_28_gram596_run32 : Option (Grid 12) := box12112_28_gram596_run32Rows.map Grid.ofRows
private theorem box12112_28_gram596_run32_eq : (box12112_28_gram596_run0.bind (run row12112Orientation.signs 29 0x864184314321648043104210845343b240314310b387b26343b2b83242514031b387b873b26343b2b83251324251b387549695865386b873b263)) = box12112_28_gram596_run32 := by decide +kernel

private theorem box12112_28_gram596_run : box12112_28_gram595_left.bind (run row12112Orientation.signs 61 0x864184314321648043104210845343b240314310b387b26343b2b83242514031b387b873b26343b2b83251324251b387549695865386b873b263b83265325132b3875386b873b863b2636532b3875386b873b863b37265325386b2638063b372863265327283b263726381635382865265328132613260322130) = box12112_28_gram596_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0x864184314321648043104210845343b240314310b387b26343b2b83242514031b387b873b26343b2b83251324251b387549695865386b873b263b83265325132b3875386b873b863b2636532b3875386b873b863b37265325386b2638063b372863265327283b263726381635382865265328132613260322130 box12112_28_gram596_run0_eq (box12112_28_gram596_run32_eq)

def box12112_28_gram596 : Tree 12 := .close 61 0x864184314321648043104210845343b240314310b387b26343b2b83242514031b387b873b26343b2b83251324251b387549695865386b873b263b83265325132b3875386b873b863b2636532b3875386b873b863b37265325386b2638063b372863265327283b263726381635382865265328132613260322130
private theorem box12112_28_gram596_checked : box12112_28_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram595_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram596_run (by decide +kernel)

private def box12112_28_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram595_right.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_28_gram597_run0 : Option (Grid 12) := box12112_28_gram597_run0Rows.map Grid.ofRows
private theorem box12112_28_gram597_run0_eq : (box12112_28_gram595_right.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_28_gram597_run0 := by decide +kernel

private theorem box12112_28_gram597_run : box12112_28_gram595_right.bind (run row12112Orientation.signs 2 0x42102130) = box12112_28_gram597_run0 :=
  box12112_28_gram597_run0_eq

private def box12112_28_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram597_run0 0 0 3 6 (9193845359897) false).map Grid.toRows)
private def box12112_28_gram597_left : Option (Grid 12) := box12112_28_gram597_leftRows.map Grid.ofRows
private theorem box12112_28_gram597_left_eq : splitChild? row12112Orientation.signs box12112_28_gram597_run0 0 0 3 6 (9193845359897) false = box12112_28_gram597_left := by decide +kernel

private def box12112_28_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram597_run0 0 0 3 6 (9193845359897) true).map Grid.toRows)
private def box12112_28_gram597_right : Option (Grid 12) := box12112_28_gram597_rightRows.map Grid.ofRows
private theorem box12112_28_gram597_right_eq : splitChild? row12112Orientation.signs box12112_28_gram597_run0 0 0 3 6 (9193845359897) true = box12112_28_gram597_right := by decide +kernel

private def box12112_28_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram597_left.bind (run row12112Orientation.signs 5 0x86737632728372636132))).map Grid.toRows)
private def box12112_28_gram598_run0 : Option (Grid 12) := box12112_28_gram598_run0Rows.map Grid.ofRows
private theorem box12112_28_gram598_run0_eq : (box12112_28_gram597_left.bind (run row12112Orientation.signs 5 0x86737632728372636132)) = box12112_28_gram598_run0 := by decide +kernel

private theorem box12112_28_gram598_run : box12112_28_gram597_left.bind (run row12112Orientation.signs 5 0x86737632728372636132) = box12112_28_gram598_run0 :=
  box12112_28_gram598_run0_eq

private def box12112_28_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram598_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram598_left : Option (Grid 12) := box12112_28_gram598_leftRows.map Grid.ofRows
private theorem box12112_28_gram598_left_eq : splitChild? row12112Orientation.signs box12112_28_gram598_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram598_left := by decide +kernel

private def box12112_28_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram598_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram598_right : Option (Grid 12) := box12112_28_gram598_rightRows.map Grid.ofRows
private theorem box12112_28_gram598_right_eq : splitChild? row12112Orientation.signs box12112_28_gram598_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram598_right := by decide +kernel

private theorem box12112_28_gram599_run : box12112_28_gram598_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram598_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram598_left

private def box12112_28_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram598_left 0 0 2 3 (84115708452944) false).map Grid.toRows)
private def box12112_28_gram599_left : Option (Grid 12) := box12112_28_gram599_leftRows.map Grid.ofRows
private theorem box12112_28_gram599_left_eq : splitChild? row12112Orientation.signs box12112_28_gram598_left 0 0 2 3 (84115708452944) false = box12112_28_gram599_left := by decide +kernel

private def box12112_28_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram598_left 0 0 2 3 (84115708452944) true).map Grid.toRows)
private def box12112_28_gram599_right : Option (Grid 12) := box12112_28_gram599_rightRows.map Grid.ofRows
private theorem box12112_28_gram599_right_eq : splitChild? row12112Orientation.signs box12112_28_gram598_left 0 0 2 3 (84115708452944) true = box12112_28_gram599_right := by decide +kernel

private def box12112_28_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram599_left.bind (run row12112Orientation.signs 9 0x619491846483438184619182863281326132))).map Grid.toRows)
private def box12112_28_gram600_run0 : Option (Grid 12) := box12112_28_gram600_run0Rows.map Grid.ofRows
private theorem box12112_28_gram600_run0_eq : (box12112_28_gram599_left.bind (run row12112Orientation.signs 9 0x619491846483438184619182863281326132)) = box12112_28_gram600_run0 := by decide +kernel

private theorem box12112_28_gram600_run : box12112_28_gram599_left.bind (run row12112Orientation.signs 9 0x619491846483438184619182863281326132) = box12112_28_gram600_run0 :=
  box12112_28_gram600_run0_eq

def box12112_28_gram600 : Tree 12 := .close 9 0x619491846483438184619182863281326132
private theorem box12112_28_gram600_checked : box12112_28_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram599_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram600_run (by decide +kernel)

private def box12112_28_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram599_right.bind (run row12112Orientation.signs 11 0x61946483918292718431432143108632813240212130))).map Grid.toRows)
private def box12112_28_gram601_run0 : Option (Grid 12) := box12112_28_gram601_run0Rows.map Grid.ofRows
private theorem box12112_28_gram601_run0_eq : (box12112_28_gram599_right.bind (run row12112Orientation.signs 11 0x61946483918292718431432143108632813240212130)) = box12112_28_gram601_run0 := by decide +kernel

private theorem box12112_28_gram601_run : box12112_28_gram599_right.bind (run row12112Orientation.signs 11 0x61946483918292718431432143108632813240212130) = box12112_28_gram601_run0 :=
  box12112_28_gram601_run0_eq

def box12112_28_gram601 : Tree 12 := .close 11 0x61946483918292718431432143108632813240212130
private theorem box12112_28_gram601_checked : box12112_28_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram599_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram601_run (by decide +kernel)

def box12112_28_gram599 : Tree 12 := .split 0 0x0 2 3 (84115708452944) box12112_28_gram600 box12112_28_gram601
private theorem box12112_28_gram599_checked : box12112_28_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram598_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram599_run box12112_28_gram599_left_eq box12112_28_gram599_right_eq box12112_28_gram600_checked box12112_28_gram601_checked

private def box12112_28_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram598_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132))).map Grid.toRows)
private def box12112_28_gram602_run0 : Option (Grid 12) := box12112_28_gram602_run0Rows.map Grid.ofRows
private theorem box12112_28_gram602_run0_eq : (box12112_28_gram598_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132)) = box12112_28_gram602_run0 := by decide +kernel

private theorem box12112_28_gram602_run : box12112_28_gram598_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132) = box12112_28_gram602_run0 :=
  box12112_28_gram602_run0_eq

def box12112_28_gram602 : Tree 12 := .close 9 0x619491846483918243818421428586328132
private theorem box12112_28_gram602_checked : box12112_28_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram598_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram602_run (by decide +kernel)

def box12112_28_gram598 : Tree 12 := .split 5 0x86737632728372636132 2 8 (-85142843986939) box12112_28_gram599 box12112_28_gram602
private theorem box12112_28_gram598_checked : box12112_28_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram597_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram598_run box12112_28_gram598_left_eq box12112_28_gram598_right_eq box12112_28_gram599_checked box12112_28_gram602_checked

private def box12112_28_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram597_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_28_gram603_run0 : Option (Grid 12) := box12112_28_gram603_run0Rows.map Grid.ofRows
private theorem box12112_28_gram603_run0_eq : (box12112_28_gram597_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_28_gram603_run0 := by decide +kernel

private theorem box12112_28_gram603_run : box12112_28_gram597_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_28_gram603_run0 :=
  box12112_28_gram603_run0_eq

private def box12112_28_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram603_run0 0 0 2 8 (-85142843986939) false).map Grid.toRows)
private def box12112_28_gram603_left : Option (Grid 12) := box12112_28_gram603_leftRows.map Grid.ofRows
private theorem box12112_28_gram603_left_eq : splitChild? row12112Orientation.signs box12112_28_gram603_run0 0 0 2 8 (-85142843986939) false = box12112_28_gram603_left := by decide +kernel

private def box12112_28_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram603_run0 0 0 2 8 (-85142843986939) true).map Grid.toRows)
private def box12112_28_gram603_right : Option (Grid 12) := box12112_28_gram603_rightRows.map Grid.ofRows
private theorem box12112_28_gram603_right_eq : splitChild? row12112Orientation.signs box12112_28_gram603_run0 0 0 2 8 (-85142843986939) true = box12112_28_gram603_right := by decide +kernel

private def box12112_28_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram603_left.bind (run row12112Orientation.signs 13 0x5496958265828632927171838652653281328130728353828032))).map Grid.toRows)
private def box12112_28_gram604_run0 : Option (Grid 12) := box12112_28_gram604_run0Rows.map Grid.ofRows
private theorem box12112_28_gram604_run0_eq : (box12112_28_gram603_left.bind (run row12112Orientation.signs 13 0x5496958265828632927171838652653281328130728353828032)) = box12112_28_gram604_run0 := by decide +kernel

private theorem box12112_28_gram604_run : box12112_28_gram603_left.bind (run row12112Orientation.signs 13 0x5496958265828632927171838652653281328130728353828032) = box12112_28_gram604_run0 :=
  box12112_28_gram604_run0_eq

private def box12112_28_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram604_run0 0 0 2 3 (84115708452944) false).map Grid.toRows)
private def box12112_28_gram604_left : Option (Grid 12) := box12112_28_gram604_leftRows.map Grid.ofRows
private theorem box12112_28_gram604_left_eq : splitChild? row12112Orientation.signs box12112_28_gram604_run0 0 0 2 3 (84115708452944) false = box12112_28_gram604_left := by decide +kernel

private def box12112_28_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram604_run0 0 0 2 3 (84115708452944) true).map Grid.toRows)
private def box12112_28_gram604_right : Option (Grid 12) := box12112_28_gram604_rightRows.map Grid.ofRows
private theorem box12112_28_gram604_right_eq : splitChild? row12112Orientation.signs box12112_28_gram604_run0 0 0 2 3 (84115708452944) true = box12112_28_gram604_right := by decide +kernel

private def box12112_28_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram604_left.bind (run row12112Orientation.signs 23 0x80548453548250324381408184615461425154969586846580636582538251828632653281326132513260322130))).map Grid.toRows)
private def box12112_28_gram605_run0 : Option (Grid 12) := box12112_28_gram605_run0Rows.map Grid.ofRows
private theorem box12112_28_gram605_run0_eq : (box12112_28_gram604_left.bind (run row12112Orientation.signs 23 0x80548453548250324381408184615461425154969586846580636582538251828632653281326132513260322130)) = box12112_28_gram605_run0 := by decide +kernel

private theorem box12112_28_gram605_run : box12112_28_gram604_left.bind (run row12112Orientation.signs 23 0x80548453548250324381408184615461425154969586846580636582538251828632653281326132513260322130) = box12112_28_gram605_run0 :=
  box12112_28_gram605_run0_eq

def box12112_28_gram605 : Tree 12 := .close 23 0x80548453548250324381408184615461425154969586846580636582538251828632653281326132513260322130
private theorem box12112_28_gram605_checked : box12112_28_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram604_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram605_run (by decide +kernel)

private def box12112_28_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram604_right.bind (run row12112Orientation.signs 14 0x60434381408184618641843143214310421081326132603240212130))).map Grid.toRows)
private def box12112_28_gram606_run0 : Option (Grid 12) := box12112_28_gram606_run0Rows.map Grid.ofRows
private theorem box12112_28_gram606_run0_eq : (box12112_28_gram604_right.bind (run row12112Orientation.signs 14 0x60434381408184618641843143214310421081326132603240212130)) = box12112_28_gram606_run0 := by decide +kernel

private theorem box12112_28_gram606_run : box12112_28_gram604_right.bind (run row12112Orientation.signs 14 0x60434381408184618641843143214310421081326132603240212130) = box12112_28_gram606_run0 :=
  box12112_28_gram606_run0_eq

def box12112_28_gram606 : Tree 12 := .close 14 0x60434381408184618641843143214310421081326132603240212130
private theorem box12112_28_gram606_checked : box12112_28_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram604_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram606_run (by decide +kernel)

def box12112_28_gram604 : Tree 12 := .split 13 0x5496958265828632927171838652653281328130728353828032 2 3 (84115708452944) box12112_28_gram605 box12112_28_gram606
private theorem box12112_28_gram604_checked : box12112_28_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram603_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram604_run box12112_28_gram604_left_eq box12112_28_gram604_right_eq box12112_28_gram605_checked box12112_28_gram606_checked

private def box12112_28_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram603_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132))).map Grid.toRows)
private def box12112_28_gram607_run0 : Option (Grid 12) := box12112_28_gram607_run0Rows.map Grid.ofRows
private theorem box12112_28_gram607_run0_eq : (box12112_28_gram603_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132)) = box12112_28_gram607_run0 := by decide +kernel

private theorem box12112_28_gram607_run : box12112_28_gram603_right.bind (run row12112Orientation.signs 9 0x619491846483918243818421428586328132) = box12112_28_gram607_run0 :=
  box12112_28_gram607_run0_eq

def box12112_28_gram607 : Tree 12 := .close 9 0x619491846483918243818421428586328132
private theorem box12112_28_gram607_checked : box12112_28_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram603_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram607_run (by decide +kernel)

def box12112_28_gram603 : Tree 12 := .split 3 0x865265326132 2 8 (-85142843986939) box12112_28_gram604 box12112_28_gram607
private theorem box12112_28_gram603_checked : box12112_28_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram597_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram603_run box12112_28_gram603_left_eq box12112_28_gram603_right_eq box12112_28_gram604_checked box12112_28_gram607_checked

def box12112_28_gram597 : Tree 12 := .split 2 0x42102130 3 6 (9193845359897) box12112_28_gram598 box12112_28_gram603
private theorem box12112_28_gram597_checked : box12112_28_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram595_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram597_run box12112_28_gram597_left_eq box12112_28_gram597_right_eq box12112_28_gram598_checked box12112_28_gram603_checked

def box12112_28_gram595 : Tree 12 := .split 1 0x4285 2 3 (76210373282339) box12112_28_gram596 box12112_28_gram597
theorem box12112_28_gram595_checked : box12112_28_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram561_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram595_run box12112_28_gram595_left_eq box12112_28_gram595_right_eq box12112_28_gram596_checked box12112_28_gram597_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
