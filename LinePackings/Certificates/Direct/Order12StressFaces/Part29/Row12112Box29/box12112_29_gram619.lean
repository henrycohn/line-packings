module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram585_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_29_gram619_run0 : Option (Grid 12) := box12112_29_gram619_run0Rows.map Grid.ofRows
private theorem box12112_29_gram619_run0_eq : (box12112_29_gram585_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_29_gram619_run0 := by decide +kernel

private theorem box12112_29_gram619_run : box12112_29_gram585_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_29_gram619_run0 :=
  box12112_29_gram619_run0_eq

private def box12112_29_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram619_run0 0 0 2 3 (76656288084196) false).map Grid.toRows)
private def box12112_29_gram619_left : Option (Grid 12) := box12112_29_gram619_leftRows.map Grid.ofRows
private theorem box12112_29_gram619_left_eq : splitChild? row12112Orientation.signs box12112_29_gram619_run0 0 0 2 3 (76656288084196) false = box12112_29_gram619_left := by decide +kernel

private def box12112_29_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram619_run0 0 0 2 3 (76656288084196) true).map Grid.toRows)
private def box12112_29_gram619_right : Option (Grid 12) := box12112_29_gram619_rightRows.map Grid.ofRows
private theorem box12112_29_gram619_right_eq : splitChild? row12112Orientation.signs box12112_29_gram619_run0 0 0 2 3 (76656288084196) true = box12112_29_gram619_right := by decide +kernel

private def box12112_29_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram619_left.bind (run row12112Orientation.signs 32 0xb142b432b1324281843143214310403143b24251b3875496b873b263b8325132b3875386b873b263b8326532b38795865386b873b263b8326532b387b863b263b3875386b873b863b372b263b372b16286327283b263726386526532813261322130))).map Grid.toRows)
private def box12112_29_gram620_run0 : Option (Grid 12) := box12112_29_gram620_run0Rows.map Grid.ofRows
private theorem box12112_29_gram620_run0_eq : (box12112_29_gram619_left.bind (run row12112Orientation.signs 32 0xb142b432b1324281843143214310403143b24251b3875496b873b263b8325132b3875386b873b263b8326532b38795865386b873b263b8326532b387b863b263b3875386b873b863b372b263b372b16286327283b263726386526532813261322130)) = box12112_29_gram620_run0 := by decide +kernel

private def box12112_29_gram620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram620_run0.bind (run row12112Orientation.signs 17 0xb142b432b1324281843143214310403143b24251b3875496b873b263b8325132b387))).map Grid.toRows)
private def box12112_29_gram620_run32 : Option (Grid 12) := box12112_29_gram620_run32Rows.map Grid.ofRows
private theorem box12112_29_gram620_run32_eq : (box12112_29_gram620_run0.bind (run row12112Orientation.signs 17 0xb142b432b1324281843143214310403143b24251b3875496b873b263b8325132b387)) = box12112_29_gram620_run32 := by decide +kernel

private theorem box12112_29_gram620_run : box12112_29_gram619_left.bind (run row12112Orientation.signs 49 0xb142b432b1324281843143214310403143b24251b3875496b873b263b8325132b3875386b873b263b8326532b38795865386b873b263b8326532b387b863b263b3875386b873b863b372b263b372b16286327283b263726386526532813261322130) = box12112_29_gram620_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb142b432b1324281843143214310403143b24251b3875496b873b263b8325132b3875386b873b263b8326532b38795865386b873b263b8326532b387b863b263b3875386b873b863b372b263b372b16286327283b263726386526532813261322130 box12112_29_gram620_run0_eq (box12112_29_gram620_run32_eq)

def box12112_29_gram620 : Tree 12 := .close 49 0xb142b432b1324281843143214310403143b24251b3875496b873b263b8325132b3875386b873b263b8326532b38795865386b873b263b8326532b387b863b263b3875386b873b863b372b263b372b16286327283b263726386526532813261322130
private theorem box12112_29_gram620_checked : box12112_29_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram619_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram620_run (by decide +kernel)

private def box12112_29_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram619_right.bind (run row12112Orientation.signs 2 0x51322130))).map Grid.toRows)
private def box12112_29_gram621_run0 : Option (Grid 12) := box12112_29_gram621_run0Rows.map Grid.ofRows
private theorem box12112_29_gram621_run0_eq : (box12112_29_gram619_right.bind (run row12112Orientation.signs 2 0x51322130)) = box12112_29_gram621_run0 := by decide +kernel

private theorem box12112_29_gram621_run : box12112_29_gram619_right.bind (run row12112Orientation.signs 2 0x51322130) = box12112_29_gram621_run0 :=
  box12112_29_gram621_run0_eq

private def box12112_29_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram621_run0 0 0 3 6 (9634827184666) false).map Grid.toRows)
private def box12112_29_gram621_left : Option (Grid 12) := box12112_29_gram621_leftRows.map Grid.ofRows
private theorem box12112_29_gram621_left_eq : splitChild? row12112Orientation.signs box12112_29_gram621_run0 0 0 3 6 (9634827184666) false = box12112_29_gram621_left := by decide +kernel

private def box12112_29_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram621_run0 0 0 3 6 (9634827184666) true).map Grid.toRows)
private def box12112_29_gram621_right : Option (Grid 12) := box12112_29_gram621_rightRows.map Grid.ofRows
private theorem box12112_29_gram621_right_eq : splitChild? row12112Orientation.signs box12112_29_gram621_run0 0 0 3 6 (9634827184666) true = box12112_29_gram621_right := by decide +kernel

private def box12112_29_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram621_left.bind (run row12112Orientation.signs 4 0x8673763272837263))).map Grid.toRows)
private def box12112_29_gram622_run0 : Option (Grid 12) := box12112_29_gram622_run0Rows.map Grid.ofRows
private theorem box12112_29_gram622_run0_eq : (box12112_29_gram621_left.bind (run row12112Orientation.signs 4 0x8673763272837263)) = box12112_29_gram622_run0 := by decide +kernel

private theorem box12112_29_gram622_run : box12112_29_gram621_left.bind (run row12112Orientation.signs 4 0x8673763272837263) = box12112_29_gram622_run0 :=
  box12112_29_gram622_run0_eq

private def box12112_29_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram622_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram622_left : Option (Grid 12) := box12112_29_gram622_leftRows.map Grid.ofRows
private theorem box12112_29_gram622_left_eq : splitChild? row12112Orientation.signs box12112_29_gram622_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram622_left := by decide +kernel

private def box12112_29_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram622_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram622_right : Option (Grid 12) := box12112_29_gram622_rightRows.map Grid.ofRows
private theorem box12112_29_gram622_right_eq : splitChild? row12112Orientation.signs box12112_29_gram622_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram622_right := by decide +kernel

private theorem box12112_29_gram623_run : box12112_29_gram622_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram622_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram622_left

private def box12112_29_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram622_left 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram623_left : Option (Grid 12) := box12112_29_gram623_leftRows.map Grid.ofRows
private theorem box12112_29_gram623_left_eq : splitChild? row12112Orientation.signs box12112_29_gram622_left 0 0 2 3 (84544481987589) false = box12112_29_gram623_left := by decide +kernel

private def box12112_29_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram622_left 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram623_right : Option (Grid 12) := box12112_29_gram623_rightRows.map Grid.ofRows
private theorem box12112_29_gram623_right_eq : splitChild? row12112Orientation.signs box12112_29_gram622_left 0 0 2 3 (84544481987589) true = box12112_29_gram623_right := by decide +kernel

private def box12112_29_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram623_left.bind (run row12112Orientation.signs 9 0x619491846483438184619182863281326132))).map Grid.toRows)
private def box12112_29_gram624_run0 : Option (Grid 12) := box12112_29_gram624_run0Rows.map Grid.ofRows
private theorem box12112_29_gram624_run0_eq : (box12112_29_gram623_left.bind (run row12112Orientation.signs 9 0x619491846483438184619182863281326132)) = box12112_29_gram624_run0 := by decide +kernel

private theorem box12112_29_gram624_run : box12112_29_gram623_left.bind (run row12112Orientation.signs 9 0x619491846483438184619182863281326132) = box12112_29_gram624_run0 :=
  box12112_29_gram624_run0_eq

def box12112_29_gram624 : Tree 12 := .close 9 0x619491846483438184619182863281326132
private theorem box12112_29_gram624_checked : box12112_29_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram623_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram624_run (by decide +kernel)

private def box12112_29_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram623_right.bind (run row12112Orientation.signs 14 0x61946483918384534321431042109362863281326132927140212130))).map Grid.toRows)
private def box12112_29_gram625_run0 : Option (Grid 12) := box12112_29_gram625_run0Rows.map Grid.ofRows
private theorem box12112_29_gram625_run0_eq : (box12112_29_gram623_right.bind (run row12112Orientation.signs 14 0x61946483918384534321431042109362863281326132927140212130)) = box12112_29_gram625_run0 := by decide +kernel

private theorem box12112_29_gram625_run : box12112_29_gram623_right.bind (run row12112Orientation.signs 14 0x61946483918384534321431042109362863281326132927140212130) = box12112_29_gram625_run0 :=
  box12112_29_gram625_run0_eq

def box12112_29_gram625 : Tree 12 := .close 14 0x61946483918384534321431042109362863281326132927140212130
private theorem box12112_29_gram625_checked : box12112_29_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram623_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram625_run (by decide +kernel)

def box12112_29_gram623 : Tree 12 := .split 0 0x0 2 3 (84544481987589) box12112_29_gram624 box12112_29_gram625
private theorem box12112_29_gram623_checked : box12112_29_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram622_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram623_run box12112_29_gram623_left_eq box12112_29_gram623_right_eq box12112_29_gram624_checked box12112_29_gram625_checked

private def box12112_29_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram622_right.bind (run row12112Orientation.signs 9 0x425154969582928642856582518286328132))).map Grid.toRows)
private def box12112_29_gram626_run0 : Option (Grid 12) := box12112_29_gram626_run0Rows.map Grid.ofRows
private theorem box12112_29_gram626_run0_eq : (box12112_29_gram622_right.bind (run row12112Orientation.signs 9 0x425154969582928642856582518286328132)) = box12112_29_gram626_run0 := by decide +kernel

private theorem box12112_29_gram626_run : box12112_29_gram622_right.bind (run row12112Orientation.signs 9 0x425154969582928642856582518286328132) = box12112_29_gram626_run0 :=
  box12112_29_gram626_run0_eq

private def box12112_29_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram626_run0 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram626_left : Option (Grid 12) := box12112_29_gram626_leftRows.map Grid.ofRows
private theorem box12112_29_gram626_left_eq : splitChild? row12112Orientation.signs box12112_29_gram626_run0 0 0 2 3 (84544481987589) false = box12112_29_gram626_left := by decide +kernel

private def box12112_29_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram626_run0 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram626_right : Option (Grid 12) := box12112_29_gram626_rightRows.map Grid.ofRows
private theorem box12112_29_gram626_right_eq : splitChild? row12112Orientation.signs box12112_29_gram626_run0 0 0 2 3 (84544481987589) true = box12112_29_gram626_right := by decide +kernel

private def box12112_29_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram626_left.bind (run row12112Orientation.signs 4 0x8431842143212130))).map Grid.toRows)
private def box12112_29_gram627_run0 : Option (Grid 12) := box12112_29_gram627_run0Rows.map Grid.ofRows
private theorem box12112_29_gram627_run0_eq : (box12112_29_gram626_left.bind (run row12112Orientation.signs 4 0x8431842143212130)) = box12112_29_gram627_run0 := by decide +kernel

private theorem box12112_29_gram627_run : box12112_29_gram626_left.bind (run row12112Orientation.signs 4 0x8431842143212130) = box12112_29_gram627_run0 :=
  box12112_29_gram627_run0_eq

def box12112_29_gram627 : Tree 12 := .close 4 0x8431842143212130
private theorem box12112_29_gram627_checked : box12112_29_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram626_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram627_run (by decide +kernel)

private def box12112_29_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram626_right.bind (run row12112Orientation.signs 8 0x61949184648391826132438184212130))).map Grid.toRows)
private def box12112_29_gram628_run0 : Option (Grid 12) := box12112_29_gram628_run0Rows.map Grid.ofRows
private theorem box12112_29_gram628_run0_eq : (box12112_29_gram626_right.bind (run row12112Orientation.signs 8 0x61949184648391826132438184212130)) = box12112_29_gram628_run0 := by decide +kernel

private theorem box12112_29_gram628_run : box12112_29_gram626_right.bind (run row12112Orientation.signs 8 0x61949184648391826132438184212130) = box12112_29_gram628_run0 :=
  box12112_29_gram628_run0_eq

def box12112_29_gram628 : Tree 12 := .close 8 0x61949184648391826132438184212130
private theorem box12112_29_gram628_checked : box12112_29_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram626_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram628_run (by decide +kernel)

def box12112_29_gram626 : Tree 12 := .split 9 0x425154969582928642856582518286328132 2 3 (84544481987589) box12112_29_gram627 box12112_29_gram628
private theorem box12112_29_gram626_checked : box12112_29_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram622_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram626_run box12112_29_gram626_left_eq box12112_29_gram626_right_eq box12112_29_gram627_checked box12112_29_gram628_checked

def box12112_29_gram622 : Tree 12 := .split 4 0x8673763272837263 2 8 (-85577842500924) box12112_29_gram623 box12112_29_gram626
private theorem box12112_29_gram622_checked : box12112_29_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram621_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram622_run box12112_29_gram622_left_eq box12112_29_gram622_right_eq box12112_29_gram623_checked box12112_29_gram626_checked

private def box12112_29_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram621_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_29_gram629_run0 : Option (Grid 12) := box12112_29_gram629_run0Rows.map Grid.ofRows
private theorem box12112_29_gram629_run0_eq : (box12112_29_gram621_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_29_gram629_run0 := by decide +kernel

private theorem box12112_29_gram629_run : box12112_29_gram621_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_29_gram629_run0 :=
  box12112_29_gram629_run0_eq

private def box12112_29_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram629_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram629_left : Option (Grid 12) := box12112_29_gram629_leftRows.map Grid.ofRows
private theorem box12112_29_gram629_left_eq : splitChild? row12112Orientation.signs box12112_29_gram629_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram629_left := by decide +kernel

private def box12112_29_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram629_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram629_right : Option (Grid 12) := box12112_29_gram629_rightRows.map Grid.ofRows
private theorem box12112_29_gram629_right_eq : splitChild? row12112Orientation.signs box12112_29_gram629_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram629_right := by decide +kernel

private def box12112_29_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram629_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b26372818132813072838032))).map Grid.toRows)
private def box12112_29_gram630_run0 : Option (Grid 12) := box12112_29_gram630_run0Rows.map Grid.ofRows
private theorem box12112_29_gram630_run0_eq : (box12112_29_gram629_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b26372818132813072838032)) = box12112_29_gram630_run0 := by decide +kernel

private theorem box12112_29_gram630_run : box12112_29_gram629_left.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b26372818132813072838032) = box12112_29_gram630_run0 :=
  box12112_29_gram630_run0_eq

private def box12112_29_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram630_run0 0 0 2 3 (84544481987589) false).map Grid.toRows)
private def box12112_29_gram630_left : Option (Grid 12) := box12112_29_gram630_leftRows.map Grid.ofRows
private theorem box12112_29_gram630_left_eq : splitChild? row12112Orientation.signs box12112_29_gram630_run0 0 0 2 3 (84544481987589) false = box12112_29_gram630_left := by decide +kernel

private def box12112_29_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram630_run0 0 0 2 3 (84544481987589) true).map Grid.toRows)
private def box12112_29_gram630_right : Option (Grid 12) := box12112_29_gram630_rightRows.map Grid.ofRows
private theorem box12112_29_gram630_right_eq : splitChild? row12112Orientation.signs box12112_29_gram630_run0 0 0 2 3 (84544481987589) true = box12112_29_gram630_right := by decide +kernel

private def box12112_29_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram630_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132))).map Grid.toRows)
private def box12112_29_gram631_run0 : Option (Grid 12) := box12112_29_gram631_run0Rows.map Grid.ofRows
private theorem box12112_29_gram631_run0_eq : (box12112_29_gram630_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132)) = box12112_29_gram631_run0 := by decide +kernel

private theorem box12112_29_gram631_run : box12112_29_gram630_left.bind (run row12112Orientation.signs 9 0x619491846483918243818461863281326132) = box12112_29_gram631_run0 :=
  box12112_29_gram631_run0_eq

def box12112_29_gram631 : Tree 12 := .close 9 0x619491846483918243818461863281326132
private theorem box12112_29_gram631_checked : box12112_29_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram630_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram631_run (by decide +kernel)

private def box12112_29_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram630_right.bind (run row12112Orientation.signs 19 0x42b3b463b2634263b372b432648184314321431042107283b263b37286328132613240212130))).map Grid.toRows)
private def box12112_29_gram632_run0 : Option (Grid 12) := box12112_29_gram632_run0Rows.map Grid.ofRows
private theorem box12112_29_gram632_run0_eq : (box12112_29_gram630_right.bind (run row12112Orientation.signs 19 0x42b3b463b2634263b372b432648184314321431042107283b263b37286328132613240212130)) = box12112_29_gram632_run0 := by decide +kernel

private theorem box12112_29_gram632_run : box12112_29_gram630_right.bind (run row12112Orientation.signs 19 0x42b3b463b2634263b372b432648184314321431042107283b263b37286328132613240212130) = box12112_29_gram632_run0 :=
  box12112_29_gram632_run0_eq

def box12112_29_gram632 : Tree 12 := .close 19 0x42b3b463b2634263b372b432648184314321431042107283b263b37286328132613240212130
private theorem box12112_29_gram632_checked : box12112_29_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram630_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram632_run (by decide +kernel)

def box12112_29_gram630 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b26372818132813072838032 2 3 (84544481987589) box12112_29_gram631 box12112_29_gram632
private theorem box12112_29_gram630_checked : box12112_29_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram629_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram630_run box12112_29_gram630_left_eq box12112_29_gram630_right_eq box12112_29_gram631_checked box12112_29_gram632_checked

private def box12112_29_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram629_right.bind (run row12112Orientation.signs 5 0x81949182846186328132))).map Grid.toRows)
private def box12112_29_gram633_run0 : Option (Grid 12) := box12112_29_gram633_run0Rows.map Grid.ofRows
private theorem box12112_29_gram633_run0_eq : (box12112_29_gram629_right.bind (run row12112Orientation.signs 5 0x81949182846186328132)) = box12112_29_gram633_run0 := by decide +kernel

private theorem box12112_29_gram633_run : box12112_29_gram629_right.bind (run row12112Orientation.signs 5 0x81949182846186328132) = box12112_29_gram633_run0 :=
  box12112_29_gram633_run0_eq

def box12112_29_gram633 : Tree 12 := .close 5 0x81949182846186328132
private theorem box12112_29_gram633_checked : box12112_29_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram629_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram633_run (by decide +kernel)

def box12112_29_gram629 : Tree 12 := .split 3 0x865265326132 2 8 (-85577842500924) box12112_29_gram630 box12112_29_gram633
private theorem box12112_29_gram629_checked : box12112_29_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram621_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram629_run box12112_29_gram629_left_eq box12112_29_gram629_right_eq box12112_29_gram630_checked box12112_29_gram633_checked

def box12112_29_gram621 : Tree 12 := .split 2 0x51322130 3 6 (9634827184666) box12112_29_gram622 box12112_29_gram629
private theorem box12112_29_gram621_checked : box12112_29_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram619_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram621_run box12112_29_gram621_left_eq box12112_29_gram621_right_eq box12112_29_gram622_checked box12112_29_gram629_checked

def box12112_29_gram619 : Tree 12 := .split 1 0x4285 2 3 (76656288084196) box12112_29_gram620 box12112_29_gram621
theorem box12112_29_gram619_checked : box12112_29_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram585_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram619_run box12112_29_gram619_left_eq box12112_29_gram619_right_eq box12112_29_gram620_checked box12112_29_gram621_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
