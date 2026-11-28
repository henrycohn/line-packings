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
private def box12112_29_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram974_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_29_gram975_run0 : Option (Grid 12) := box12112_29_gram975_run0Rows.map Grid.ofRows
private theorem box12112_29_gram975_run0_eq : (box12112_29_gram974_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_29_gram975_run0 := by decide +kernel

private theorem box12112_29_gram975_run : box12112_29_gram974_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_29_gram975_run0 :=
  box12112_29_gram975_run0_eq

private def box12112_29_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram975_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram975_left : Option (Grid 12) := box12112_29_gram975_leftRows.map Grid.ofRows
private theorem box12112_29_gram975_left_eq : splitChild? row12112Orientation.signs box12112_29_gram975_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram975_left := by decide +kernel

private def box12112_29_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram975_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram975_right : Option (Grid 12) := box12112_29_gram975_rightRows.map Grid.ofRows
private theorem box12112_29_gram975_right_eq : splitChild? row12112Orientation.signs box12112_29_gram975_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram975_right := by decide +kernel

private theorem box12112_29_gram976_run : box12112_29_gram975_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram975_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram975_left

private def box12112_29_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram975_left 0 0 2 3 (76785105136809) false).map Grid.toRows)
private def box12112_29_gram976_left : Option (Grid 12) := box12112_29_gram976_leftRows.map Grid.ofRows
private theorem box12112_29_gram976_left_eq : splitChild? row12112Orientation.signs box12112_29_gram975_left 0 0 2 3 (76785105136809) false = box12112_29_gram976_left := by decide +kernel

private def box12112_29_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram975_left 0 0 2 3 (76785105136809) true).map Grid.toRows)
private def box12112_29_gram976_right : Option (Grid 12) := box12112_29_gram976_rightRows.map Grid.ofRows
private theorem box12112_29_gram976_right_eq : splitChild? row12112Orientation.signs box12112_29_gram975_left 0 0 2 3 (76785105136809) true = box12112_29_gram976_right := by decide +kernel

private def box12112_29_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram976_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130))).map Grid.toRows)
private def box12112_29_gram977_run0 : Option (Grid 12) := box12112_29_gram977_run0Rows.map Grid.ofRows
private theorem box12112_29_gram977_run0_eq : (box12112_29_gram976_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130)) = box12112_29_gram977_run0 := by decide +kernel

private theorem box12112_29_gram977_run : box12112_29_gram976_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130) = box12112_29_gram977_run0 :=
  box12112_29_gram977_run0_eq

private def box12112_29_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram977_run0 0 0 3 6 (33128308897353) false).map Grid.toRows)
private def box12112_29_gram977_left : Option (Grid 12) := box12112_29_gram977_leftRows.map Grid.ofRows
private theorem box12112_29_gram977_left_eq : splitChild? row12112Orientation.signs box12112_29_gram977_run0 0 0 3 6 (33128308897353) false = box12112_29_gram977_left := by decide +kernel

private def box12112_29_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram977_run0 0 0 3 6 (33128308897353) true).map Grid.toRows)
private def box12112_29_gram977_right : Option (Grid 12) := box12112_29_gram977_rightRows.map Grid.ofRows
private theorem box12112_29_gram977_right_eq : splitChild? row12112Orientation.signs box12112_29_gram977_run0 0 0 3 6 (33128308897353) true = box12112_29_gram977_right := by decide +kernel

private def box12112_29_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram977_left.bind (run row12112Orientation.signs 4 0x72637683b2636132))).map Grid.toRows)
private def box12112_29_gram978_run0 : Option (Grid 12) := box12112_29_gram978_run0Rows.map Grid.ofRows
private theorem box12112_29_gram978_run0_eq : (box12112_29_gram977_left.bind (run row12112Orientation.signs 4 0x72637683b2636132)) = box12112_29_gram978_run0 := by decide +kernel

private theorem box12112_29_gram978_run : box12112_29_gram977_left.bind (run row12112Orientation.signs 4 0x72637683b2636132) = box12112_29_gram978_run0 :=
  box12112_29_gram978_run0_eq

private def box12112_29_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram978_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram978_left : Option (Grid 12) := box12112_29_gram978_leftRows.map Grid.ofRows
private theorem box12112_29_gram978_left_eq : splitChild? row12112Orientation.signs box12112_29_gram978_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram978_left := by decide +kernel

private def box12112_29_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram978_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram978_right : Option (Grid 12) := box12112_29_gram978_rightRows.map Grid.ofRows
private theorem box12112_29_gram978_right_eq : splitChild? row12112Orientation.signs box12112_29_gram978_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram978_right := by decide +kernel

private def box12112_29_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram978_left.bind (run row12112Orientation.signs 4 0x9163936292717283))).map Grid.toRows)
private def box12112_29_gram979_run0 : Option (Grid 12) := box12112_29_gram979_run0Rows.map Grid.ofRows
private theorem box12112_29_gram979_run0_eq : (box12112_29_gram978_left.bind (run row12112Orientation.signs 4 0x9163936292717283)) = box12112_29_gram979_run0 := by decide +kernel

private theorem box12112_29_gram979_run : box12112_29_gram978_left.bind (run row12112Orientation.signs 4 0x9163936292717283) = box12112_29_gram979_run0 :=
  box12112_29_gram979_run0_eq

private def box12112_29_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram979_run0 0 0 2 3 (68875441724647) false).map Grid.toRows)
private def box12112_29_gram979_left : Option (Grid 12) := box12112_29_gram979_leftRows.map Grid.ofRows
private theorem box12112_29_gram979_left_eq : splitChild? row12112Orientation.signs box12112_29_gram979_run0 0 0 2 3 (68875441724647) false = box12112_29_gram979_left := by decide +kernel

private def box12112_29_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram979_run0 0 0 2 3 (68875441724647) true).map Grid.toRows)
private def box12112_29_gram979_right : Option (Grid 12) := box12112_29_gram979_rightRows.map Grid.ofRows
private theorem box12112_29_gram979_right_eq : splitChild? row12112Orientation.signs box12112_29_gram979_run0 0 0 2 3 (68875441724647) true = box12112_29_gram979_right := by decide +kernel

private def box12112_29_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram979_left.bind (run row12112Orientation.signs 23 0x217371b272b1b271b1a5b563b263b372b172653271325132b276a194768372839183538293628632813292712130))).map Grid.toRows)
private def box12112_29_gram980_run0 : Option (Grid 12) := box12112_29_gram980_run0Rows.map Grid.ofRows
private theorem box12112_29_gram980_run0_eq : (box12112_29_gram979_left.bind (run row12112Orientation.signs 23 0x217371b272b1b271b1a5b563b263b372b172653271325132b276a194768372839183538293628632813292712130)) = box12112_29_gram980_run0 := by decide +kernel

private theorem box12112_29_gram980_run : box12112_29_gram979_left.bind (run row12112Orientation.signs 23 0x217371b272b1b271b1a5b563b263b372b172653271325132b276a194768372839183538293628632813292712130) = box12112_29_gram980_run0 :=
  box12112_29_gram980_run0_eq

def box12112_29_gram980 : Tree 12 := .close 23 0x217371b272b1b271b1a5b563b263b372b172653271325132b276a194768372839183538293628632813292712130
private theorem box12112_29_gram980_checked : box12112_29_gram980.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram979_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram980_run (by decide +kernel)

private def box12112_29_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram979_right.bind (run row12112Orientation.signs 32 0x85328251532151bab1a5b563b372b172a152a2b1b1a5b563b263b372b172b263b3727132b27676837283518286328132728586528152653251327521a19472839183538293628132513292712130))).map Grid.toRows)
private def box12112_29_gram981_run0 : Option (Grid 12) := box12112_29_gram981_run0Rows.map Grid.ofRows
private theorem box12112_29_gram981_run0_eq : (box12112_29_gram979_right.bind (run row12112Orientation.signs 32 0x85328251532151bab1a5b563b372b172a152a2b1b1a5b563b263b372b172b263b3727132b27676837283518286328132728586528152653251327521a19472839183538293628132513292712130)) = box12112_29_gram981_run0 := by decide +kernel

private def box12112_29_gram981_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram981_run0.bind (run row12112Orientation.signs 7 0x85328251532151bab1a5b563b372))).map Grid.toRows)
private def box12112_29_gram981_run32 : Option (Grid 12) := box12112_29_gram981_run32Rows.map Grid.ofRows
private theorem box12112_29_gram981_run32_eq : (box12112_29_gram981_run0.bind (run row12112Orientation.signs 7 0x85328251532151bab1a5b563b372)) = box12112_29_gram981_run32 := by decide +kernel

private theorem box12112_29_gram981_run : box12112_29_gram979_right.bind (run row12112Orientation.signs 39 0x85328251532151bab1a5b563b372b172a152a2b1b1a5b563b263b372b172b263b3727132b27676837283518286328132728586528152653251327521a19472839183538293628132513292712130) = box12112_29_gram981_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x85328251532151bab1a5b563b372b172a152a2b1b1a5b563b263b372b172b263b3727132b27676837283518286328132728586528152653251327521a19472839183538293628132513292712130 box12112_29_gram981_run0_eq (box12112_29_gram981_run32_eq)

def box12112_29_gram981 : Tree 12 := .close 39 0x85328251532151bab1a5b563b372b172a152a2b1b1a5b563b263b372b172b263b3727132b27676837283518286328132728586528152653251327521a19472839183538293628132513292712130
private theorem box12112_29_gram981_checked : box12112_29_gram981.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram979_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram981_run (by decide +kernel)

def box12112_29_gram979 : Tree 12 := .split 4 0x9163936292717283 2 3 (68875441724647) box12112_29_gram980 box12112_29_gram981
private theorem box12112_29_gram979_checked : box12112_29_gram979.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram978_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram979_run box12112_29_gram979_left_eq box12112_29_gram979_right_eq box12112_29_gram980_checked box12112_29_gram981_checked

private def box12112_29_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram978_right.bind (run row12112Orientation.signs 32 0x615454b3b563b46343b25482b372b4326481428184314321431042104081403153868465b26343b2b37265324251549695865386b263b3726532b2635182b37286328132513242857283816353828652))).map Grid.toRows)
private def box12112_29_gram982_run0 : Option (Grid 12) := box12112_29_gram982_run0Rows.map Grid.ofRows
private theorem box12112_29_gram982_run0_eq : (box12112_29_gram978_right.bind (run row12112Orientation.signs 32 0x615454b3b563b46343b25482b372b4326481428184314321431042104081403153868465b26343b2b37265324251549695865386b263b3726532b2635182b37286328132513242857283816353828652)) = box12112_29_gram982_run0 := by decide +kernel

private def box12112_29_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram982_run0.bind (run row12112Orientation.signs 8 0x615454b3b563b46343b25482b372b432))).map Grid.toRows)
private def box12112_29_gram982_run32 : Option (Grid 12) := box12112_29_gram982_run32Rows.map Grid.ofRows
private theorem box12112_29_gram982_run32_eq : (box12112_29_gram982_run0.bind (run row12112Orientation.signs 8 0x615454b3b563b46343b25482b372b432)) = box12112_29_gram982_run32 := by decide +kernel

private theorem box12112_29_gram982_run : box12112_29_gram978_right.bind (run row12112Orientation.signs 40 0x615454b3b563b46343b25482b372b4326481428184314321431042104081403153868465b26343b2b37265324251549695865386b263b3726532b2635182b37286328132513242857283816353828652) = box12112_29_gram982_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x615454b3b563b46343b25482b372b4326481428184314321431042104081403153868465b26343b2b37265324251549695865386b263b3726532b2635182b37286328132513242857283816353828652 box12112_29_gram982_run0_eq (box12112_29_gram982_run32_eq)

def box12112_29_gram982 : Tree 12 := .close 40 0x615454b3b563b46343b25482b372b4326481428184314321431042104081403153868465b26343b2b37265324251549695865386b263b3726532b2635182b37286328132513242857283816353828652
private theorem box12112_29_gram982_checked : box12112_29_gram982.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram978_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram982_run (by decide +kernel)

def box12112_29_gram978 : Tree 12 := .split 4 0x72637683b2636132 2 8 (-108078129635757) box12112_29_gram979 box12112_29_gram982
private theorem box12112_29_gram978_checked : box12112_29_gram978.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram977_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram978_run box12112_29_gram978_left_eq box12112_29_gram978_right_eq box12112_29_gram979_checked box12112_29_gram982_checked

private def box12112_29_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram977_right.bind (run row12112Orientation.signs 7 0x9163936292717263768365326132))).map Grid.toRows)
private def box12112_29_gram983_run0 : Option (Grid 12) := box12112_29_gram983_run0Rows.map Grid.ofRows
private theorem box12112_29_gram983_run0_eq : (box12112_29_gram977_right.bind (run row12112Orientation.signs 7 0x9163936292717263768365326132)) = box12112_29_gram983_run0 := by decide +kernel

private theorem box12112_29_gram983_run : box12112_29_gram977_right.bind (run row12112Orientation.signs 7 0x9163936292717263768365326132) = box12112_29_gram983_run0 :=
  box12112_29_gram983_run0_eq

private def box12112_29_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram983_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram983_left : Option (Grid 12) := box12112_29_gram983_leftRows.map Grid.ofRows
private theorem box12112_29_gram983_left_eq : splitChild? row12112Orientation.signs box12112_29_gram983_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram983_left := by decide +kernel

private def box12112_29_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram983_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram983_right : Option (Grid 12) := box12112_29_gram983_rightRows.map Grid.ofRows
private theorem box12112_29_gram983_right_eq : splitChild? row12112Orientation.signs box12112_29_gram983_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram983_right := by decide +kernel

private def box12112_29_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram983_left.bind (run row12112Orientation.signs 5 0x86528152513272835382))).map Grid.toRows)
private def box12112_29_gram984_run0 : Option (Grid 12) := box12112_29_gram984_run0Rows.map Grid.ofRows
private theorem box12112_29_gram984_run0_eq : (box12112_29_gram983_left.bind (run row12112Orientation.signs 5 0x86528152513272835382)) = box12112_29_gram984_run0 := by decide +kernel

private theorem box12112_29_gram984_run : box12112_29_gram983_left.bind (run row12112Orientation.signs 5 0x86528152513272835382) = box12112_29_gram984_run0 :=
  box12112_29_gram984_run0_eq

private def box12112_29_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram984_run0 0 0 2 3 (68875441724647) false).map Grid.toRows)
private def box12112_29_gram984_left : Option (Grid 12) := box12112_29_gram984_leftRows.map Grid.ofRows
private theorem box12112_29_gram984_left_eq : splitChild? row12112Orientation.signs box12112_29_gram984_run0 0 0 2 3 (68875441724647) false = box12112_29_gram984_left := by decide +kernel

private def box12112_29_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram984_run0 0 0 2 3 (68875441724647) true).map Grid.toRows)
private def box12112_29_gram984_right : Option (Grid 12) := box12112_29_gram984_rightRows.map Grid.ofRows
private theorem box12112_29_gram984_right_eq : splitChild? row12112Orientation.signs box12112_29_gram984_run0 0 0 2 3 (68875441724647) true = box12112_29_gram984_right := by decide +kernel

private def box12112_29_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram984_left.bind (run row12112Orientation.signs 12 0x619491848461645154969586863265328132613251322130))).map Grid.toRows)
private def box12112_29_gram985_run0 : Option (Grid 12) := box12112_29_gram985_run0Rows.map Grid.ofRows
private theorem box12112_29_gram985_run0_eq : (box12112_29_gram984_left.bind (run row12112Orientation.signs 12 0x619491848461645154969586863265328132613251322130)) = box12112_29_gram985_run0 := by decide +kernel

private theorem box12112_29_gram985_run : box12112_29_gram984_left.bind (run row12112Orientation.signs 12 0x619491848461645154969586863265328132613251322130) = box12112_29_gram985_run0 :=
  box12112_29_gram985_run0_eq

def box12112_29_gram985 : Tree 12 := .close 12 0x619491848461645154969586863265328132613251322130
private theorem box12112_29_gram985_checked : box12112_29_gram985.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram984_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram985_run (by decide +kernel)

private def box12112_29_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram984_right.bind (run row12112Orientation.signs 32 0xa154a1b2a152b132a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b37271327283b2635182b3728132728581526532513275217285a1947583728391837563b2635382936281326132513292712130))).map Grid.toRows)
private def box12112_29_gram986_run0 : Option (Grid 12) := box12112_29_gram986_run0Rows.map Grid.ofRows
private theorem box12112_29_gram986_run0_eq : (box12112_29_gram984_right.bind (run row12112Orientation.signs 32 0xa154a1b2a152b132a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b37271327283b2635182b3728132728581526532513275217285a1947583728391837563b2635382936281326132513292712130)) = box12112_29_gram986_run0 := by decide +kernel

private def box12112_29_gram986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram986_run0.bind (run row12112Orientation.signs 15 0xa154a1b2a152b132a2b15461a25151bab1a5b563b263b372b172a152a2b1))).map Grid.toRows)
private def box12112_29_gram986_run32 : Option (Grid 12) := box12112_29_gram986_run32Rows.map Grid.ofRows
private theorem box12112_29_gram986_run32_eq : (box12112_29_gram986_run0.bind (run row12112Orientation.signs 15 0xa154a1b2a152b132a2b15461a25151bab1a5b563b263b372b172a152a2b1)) = box12112_29_gram986_run32 := by decide +kernel

private theorem box12112_29_gram986_run : box12112_29_gram984_right.bind (run row12112Orientation.signs 47 0xa154a1b2a152b132a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b37271327283b2635182b3728132728581526532513275217285a1947583728391837563b2635382936281326132513292712130) = box12112_29_gram986_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xa154a1b2a152b132a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b37271327283b2635182b3728132728581526532513275217285a1947583728391837563b2635382936281326132513292712130 box12112_29_gram986_run0_eq (box12112_29_gram986_run32_eq)

def box12112_29_gram986 : Tree 12 := .close 47 0xa154a1b2a152b132a2b15461a25151bab1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b37271327283b2635182b3728132728581526532513275217285a1947583728391837563b2635382936281326132513292712130
private theorem box12112_29_gram986_checked : box12112_29_gram986.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram984_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram986_run (by decide +kernel)

def box12112_29_gram984 : Tree 12 := .split 5 0x86528152513272835382 2 3 (68875441724647) box12112_29_gram985 box12112_29_gram986
private theorem box12112_29_gram984_checked : box12112_29_gram984.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram983_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram984_run box12112_29_gram984_left_eq box12112_29_gram984_right_eq box12112_29_gram985_checked box12112_29_gram986_checked

private def box12112_29_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram983_right.bind (run row12112Orientation.signs 20 0x81424281846142968465619464816451549695869286846565829182518286328132513281638652))).map Grid.toRows)
private def box12112_29_gram987_run0 : Option (Grid 12) := box12112_29_gram987_run0Rows.map Grid.ofRows
private theorem box12112_29_gram987_run0_eq : (box12112_29_gram983_right.bind (run row12112Orientation.signs 20 0x81424281846142968465619464816451549695869286846565829182518286328132513281638652)) = box12112_29_gram987_run0 := by decide +kernel

private theorem box12112_29_gram987_run : box12112_29_gram983_right.bind (run row12112Orientation.signs 20 0x81424281846142968465619464816451549695869286846565829182518286328132513281638652) = box12112_29_gram987_run0 :=
  box12112_29_gram987_run0_eq

def box12112_29_gram987 : Tree 12 := .close 20 0x81424281846142968465619464816451549695869286846565829182518286328132513281638652
private theorem box12112_29_gram987_checked : box12112_29_gram987.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram983_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram987_run (by decide +kernel)

def box12112_29_gram983 : Tree 12 := .split 7 0x9163936292717263768365326132 2 8 (-108078129635757) box12112_29_gram984 box12112_29_gram987
private theorem box12112_29_gram983_checked : box12112_29_gram983.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram977_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram983_run box12112_29_gram983_left_eq box12112_29_gram983_right_eq box12112_29_gram984_checked box12112_29_gram987_checked

def box12112_29_gram977 : Tree 12 := .split 5 0xb1628652653261322130 3 6 (33128308897353) box12112_29_gram978 box12112_29_gram983
private theorem box12112_29_gram977_checked : box12112_29_gram977.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram976_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram977_run box12112_29_gram977_left_eq box12112_29_gram977_right_eq box12112_29_gram978_checked box12112_29_gram983_checked

private def box12112_29_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram976_right.bind (run row12112Orientation.signs 7 0x9271752172838132513272302130))).map Grid.toRows)
private def box12112_29_gram988_run0 : Option (Grid 12) := box12112_29_gram988_run0Rows.map Grid.ofRows
private theorem box12112_29_gram988_run0_eq : (box12112_29_gram976_right.bind (run row12112Orientation.signs 7 0x9271752172838132513272302130)) = box12112_29_gram988_run0 := by decide +kernel

private theorem box12112_29_gram988_run : box12112_29_gram976_right.bind (run row12112Orientation.signs 7 0x9271752172838132513272302130) = box12112_29_gram988_run0 :=
  box12112_29_gram988_run0_eq

private def box12112_29_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram988_run0 0 0 3 6 (33128308897353) false).map Grid.toRows)
private def box12112_29_gram988_left : Option (Grid 12) := box12112_29_gram988_leftRows.map Grid.ofRows
private theorem box12112_29_gram988_left_eq : splitChild? row12112Orientation.signs box12112_29_gram988_run0 0 0 3 6 (33128308897353) false = box12112_29_gram988_left := by decide +kernel

private def box12112_29_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram988_run0 0 0 3 6 (33128308897353) true).map Grid.toRows)
private def box12112_29_gram988_right : Option (Grid 12) := box12112_29_gram988_rightRows.map Grid.ofRows
private theorem box12112_29_gram988_right_eq : splitChild? row12112Orientation.signs box12112_29_gram988_run0 0 0 3 6 (33128308897353) true = box12112_29_gram988_right := by decide +kernel

private def box12112_29_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram988_left.bind (run row12112Orientation.signs 7 0x9362927191838673936290626032))).map Grid.toRows)
private def box12112_29_gram989_run0 : Option (Grid 12) := box12112_29_gram989_run0Rows.map Grid.ofRows
private theorem box12112_29_gram989_run0_eq : (box12112_29_gram988_left.bind (run row12112Orientation.signs 7 0x9362927191838673936290626032)) = box12112_29_gram989_run0 := by decide +kernel

private theorem box12112_29_gram989_run : box12112_29_gram988_left.bind (run row12112Orientation.signs 7 0x9362927191838673936290626032) = box12112_29_gram989_run0 :=
  box12112_29_gram989_run0_eq

private def box12112_29_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram989_run0 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram989_left : Option (Grid 12) := box12112_29_gram989_leftRows.map Grid.ofRows
private theorem box12112_29_gram989_left_eq : splitChild? row12112Orientation.signs box12112_29_gram989_run0 0 0 2 8 (-108078129635757) false = box12112_29_gram989_left := by decide +kernel

private def box12112_29_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram989_run0 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram989_right : Option (Grid 12) := box12112_29_gram989_rightRows.map Grid.ofRows
private theorem box12112_29_gram989_right_eq : splitChild? row12112Orientation.signs box12112_29_gram989_run0 0 0 2 8 (-108078129635757) true = box12112_29_gram989_right := by decide +kernel

private def box12112_29_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram989_left.bind (run row12112Orientation.signs 9 0x869090717285706376837283918386328132))).map Grid.toRows)
private def box12112_29_gram990_run0 : Option (Grid 12) := box12112_29_gram990_run0Rows.map Grid.ofRows
private theorem box12112_29_gram990_run0_eq : (box12112_29_gram989_left.bind (run row12112Orientation.signs 9 0x869090717285706376837283918386328132)) = box12112_29_gram990_run0 := by decide +kernel

private theorem box12112_29_gram990_run : box12112_29_gram989_left.bind (run row12112Orientation.signs 9 0x869090717285706376837283918386328132) = box12112_29_gram990_run0 :=
  box12112_29_gram990_run0_eq

private def box12112_29_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram990_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram990_left : Option (Grid 12) := box12112_29_gram990_leftRows.map Grid.ofRows
private theorem box12112_29_gram990_left_eq : splitChild? row12112Orientation.signs box12112_29_gram990_run0 0 0 2 3 (84694768548971) false = box12112_29_gram990_left := by decide +kernel

private def box12112_29_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram990_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram990_right : Option (Grid 12) := box12112_29_gram990_rightRows.map Grid.ofRows
private theorem box12112_29_gram990_right_eq : splitChild? row12112Orientation.signs box12112_29_gram990_run0 0 0 2 3 (84694768548971) true = box12112_29_gram990_right := by decide +kernel

private def box12112_29_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram990_left.bind (run row12112Orientation.signs 15 0x619464304031432143914251421091839362815281326132513292712130))).map Grid.toRows)
private def box12112_29_gram991_run0 : Option (Grid 12) := box12112_29_gram991_run0Rows.map Grid.ofRows
private theorem box12112_29_gram991_run0_eq : (box12112_29_gram990_left.bind (run row12112Orientation.signs 15 0x619464304031432143914251421091839362815281326132513292712130)) = box12112_29_gram991_run0 := by decide +kernel

private theorem box12112_29_gram991_run : box12112_29_gram990_left.bind (run row12112Orientation.signs 15 0x619464304031432143914251421091839362815281326132513292712130) = box12112_29_gram991_run0 :=
  box12112_29_gram991_run0_eq

def box12112_29_gram991 : Tree 12 := .close 15 0x619464304031432143914251421091839362815281326132513292712130
private theorem box12112_29_gram991_checked : box12112_29_gram991.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram990_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram991_run (by decide +kernel)

private def box12112_29_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram990_right.bind (run row12112Orientation.signs 31 0x2196928661946483918386929362849143919271928672858193978391838692938293629271752192867285728391837183936286328132613275212130))).map Grid.toRows)
private def box12112_29_gram992_run0 : Option (Grid 12) := box12112_29_gram992_run0Rows.map Grid.ofRows
private theorem box12112_29_gram992_run0_eq : (box12112_29_gram990_right.bind (run row12112Orientation.signs 31 0x2196928661946483918386929362849143919271928672858193978391838692938293629271752192867285728391837183936286328132613275212130)) = box12112_29_gram992_run0 := by decide +kernel

private theorem box12112_29_gram992_run : box12112_29_gram990_right.bind (run row12112Orientation.signs 31 0x2196928661946483918386929362849143919271928672858193978391838692938293629271752192867285728391837183936286328132613275212130) = box12112_29_gram992_run0 :=
  box12112_29_gram992_run0_eq

def box12112_29_gram992 : Tree 12 := .close 31 0x2196928661946483918386929362849143919271928672858193978391838692938293629271752192867285728391837183936286328132613275212130
private theorem box12112_29_gram992_checked : box12112_29_gram992.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram990_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram992_run (by decide +kernel)

def box12112_29_gram990 : Tree 12 := .split 9 0x869090717285706376837283918386328132 2 3 (84694768548971) box12112_29_gram991 box12112_29_gram992
private theorem box12112_29_gram990_checked : box12112_29_gram990.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram989_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram990_run box12112_29_gram990_left_eq box12112_29_gram990_right_eq box12112_29_gram991_checked box12112_29_gram992_checked

private def box12112_29_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram989_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_29_gram993_run0 : Option (Grid 12) := box12112_29_gram993_run0Rows.map Grid.ofRows
private theorem box12112_29_gram993_run0_eq : (box12112_29_gram989_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_29_gram993_run0 := by decide +kernel

private theorem box12112_29_gram993_run : box12112_29_gram989_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_29_gram993_run0 :=
  box12112_29_gram993_run0_eq

private def box12112_29_gram993_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram993_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram993_left : Option (Grid 12) := box12112_29_gram993_leftRows.map Grid.ofRows
private theorem box12112_29_gram993_left_eq : splitChild? row12112Orientation.signs box12112_29_gram993_run0 0 0 2 3 (84694768548971) false = box12112_29_gram993_left := by decide +kernel

private def box12112_29_gram993_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram993_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram993_right : Option (Grid 12) := box12112_29_gram993_rightRows.map Grid.ofRows
private theorem box12112_29_gram993_right_eq : splitChild? row12112Orientation.signs box12112_29_gram993_run0 0 0 2 3 (84694768548971) true = box12112_29_gram993_right := by decide +kernel

private def box12112_29_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram993_left.bind (run row12112Orientation.signs 32 0x61946481645151bab1a5b563a182b372b1725461a2515496a8b5b873b563b26395825182b372813292718173b263b372865265327132a19472839183b263b163538293628132613251322130))).map Grid.toRows)
private def box12112_29_gram994_run0 : Option (Grid 12) := box12112_29_gram994_run0Rows.map Grid.ofRows
private theorem box12112_29_gram994_run0_eq : (box12112_29_gram993_left.bind (run row12112Orientation.signs 32 0x61946481645151bab1a5b563a182b372b1725461a2515496a8b5b873b563b26395825182b372813292718173b263b372865265327132a19472839183b263b163538293628132613251322130)) = box12112_29_gram994_run0 := by decide +kernel

private def box12112_29_gram994_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram994_run0.bind (run row12112Orientation.signs 6 0x61946481645151bab1a5b563))).map Grid.toRows)
private def box12112_29_gram994_run32 : Option (Grid 12) := box12112_29_gram994_run32Rows.map Grid.ofRows
private theorem box12112_29_gram994_run32_eq : (box12112_29_gram994_run0.bind (run row12112Orientation.signs 6 0x61946481645151bab1a5b563)) = box12112_29_gram994_run32 := by decide +kernel

private theorem box12112_29_gram994_run : box12112_29_gram993_left.bind (run row12112Orientation.signs 38 0x61946481645151bab1a5b563a182b372b1725461a2515496a8b5b873b563b26395825182b372813292718173b263b372865265327132a19472839183b263b163538293628132613251322130) = box12112_29_gram994_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x61946481645151bab1a5b563a182b372b1725461a2515496a8b5b873b563b26395825182b372813292718173b263b372865265327132a19472839183b263b163538293628132613251322130 box12112_29_gram994_run0_eq (box12112_29_gram994_run32_eq)

def box12112_29_gram994 : Tree 12 := .close 38 0x61946481645151bab1a5b563a182b372b1725461a2515496a8b5b873b563b26395825182b372813292718173b263b372865265327132a19472839183b263b163538293628132613251322130
private theorem box12112_29_gram994_checked : box12112_29_gram994.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram993_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram994_run (by decide +kernel)

private def box12112_29_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram993_right.bind (run row12112Orientation.signs 10 0x9071706376324251728391838132513260322130))).map Grid.toRows)
private def box12112_29_gram995_run0 : Option (Grid 12) := box12112_29_gram995_run0Rows.map Grid.ofRows
private theorem box12112_29_gram995_run0_eq : (box12112_29_gram993_right.bind (run row12112Orientation.signs 10 0x9071706376324251728391838132513260322130)) = box12112_29_gram995_run0 := by decide +kernel

private theorem box12112_29_gram995_run : box12112_29_gram993_right.bind (run row12112Orientation.signs 10 0x9071706376324251728391838132513260322130) = box12112_29_gram995_run0 :=
  box12112_29_gram995_run0_eq

private def box12112_29_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram995_run0 0 0 3 6 (27254938469181) false).map Grid.toRows)
private def box12112_29_gram995_left : Option (Grid 12) := box12112_29_gram995_leftRows.map Grid.ofRows
private theorem box12112_29_gram995_left_eq : splitChild? row12112Orientation.signs box12112_29_gram995_run0 0 0 3 6 (27254938469181) false = box12112_29_gram995_left := by decide +kernel

private def box12112_29_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram995_run0 0 0 3 6 (27254938469181) true).map Grid.toRows)
private def box12112_29_gram995_right : Option (Grid 12) := box12112_29_gram995_rightRows.map Grid.ofRows
private theorem box12112_29_gram995_right_eq : splitChild? row12112Orientation.signs box12112_29_gram995_run0 0 0 3 6 (27254938469181) true = box12112_29_gram995_right := by decide +kernel

private def box12112_29_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram995_left.bind (run row12112Orientation.signs 18 0x619464304321439140314210936243919271918371838163936292718690906261326032))).map Grid.toRows)
private def box12112_29_gram996_run0 : Option (Grid 12) := box12112_29_gram996_run0Rows.map Grid.ofRows
private theorem box12112_29_gram996_run0_eq : (box12112_29_gram995_left.bind (run row12112Orientation.signs 18 0x619464304321439140314210936243919271918371838163936292718690906261326032)) = box12112_29_gram996_run0 := by decide +kernel

private theorem box12112_29_gram996_run : box12112_29_gram995_left.bind (run row12112Orientation.signs 18 0x619464304321439140314210936243919271918371838163936292718690906261326032) = box12112_29_gram996_run0 :=
  box12112_29_gram996_run0_eq

def box12112_29_gram996 : Tree 12 := .close 18 0x619464304321439140314210936243919271918371838163936292718690906261326032
private theorem box12112_29_gram996_checked : box12112_29_gram996.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram995_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram996_run (by decide +kernel)

private def box12112_29_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram995_right.bind (run row12112Orientation.signs 21 0x619464304031432142104391918381639362927186909183718381639071869070639362906261326032))).map Grid.toRows)
private def box12112_29_gram997_run0 : Option (Grid 12) := box12112_29_gram997_run0Rows.map Grid.ofRows
private theorem box12112_29_gram997_run0_eq : (box12112_29_gram995_right.bind (run row12112Orientation.signs 21 0x619464304031432142104391918381639362927186909183718381639071869070639362906261326032)) = box12112_29_gram997_run0 := by decide +kernel

private theorem box12112_29_gram997_run : box12112_29_gram995_right.bind (run row12112Orientation.signs 21 0x619464304031432142104391918381639362927186909183718381639071869070639362906261326032) = box12112_29_gram997_run0 :=
  box12112_29_gram997_run0_eq

def box12112_29_gram997 : Tree 12 := .close 21 0x619464304031432142104391918381639362927186909183718381639071869070639362906261326032
private theorem box12112_29_gram997_checked : box12112_29_gram997.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram995_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram997_run (by decide +kernel)

def box12112_29_gram995 : Tree 12 := .split 10 0x9071706376324251728391838132513260322130 3 6 (27254938469181) box12112_29_gram996 box12112_29_gram997
private theorem box12112_29_gram995_checked : box12112_29_gram995.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram993_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram995_run box12112_29_gram995_left_eq box12112_29_gram995_right_eq box12112_29_gram996_checked box12112_29_gram997_checked

def box12112_29_gram993 : Tree 12 := .split 1 0x7285 2 3 (84694768548971) box12112_29_gram994 box12112_29_gram995
private theorem box12112_29_gram993_checked : box12112_29_gram993.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram989_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram993_run box12112_29_gram993_left_eq box12112_29_gram993_right_eq box12112_29_gram994_checked box12112_29_gram995_checked

def box12112_29_gram989 : Tree 12 := .split 7 0x9362927191838673936290626032 2 8 (-108078129635757) box12112_29_gram990 box12112_29_gram993
private theorem box12112_29_gram989_checked : box12112_29_gram989.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram988_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram989_run box12112_29_gram989_left_eq box12112_29_gram989_right_eq box12112_29_gram990_checked box12112_29_gram993_checked

private theorem box12112_29_gram998_run : box12112_29_gram988_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram988_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram988_right

private def box12112_29_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram988_right 0 0 2 8 (-108078129635757) false).map Grid.toRows)
private def box12112_29_gram998_left : Option (Grid 12) := box12112_29_gram998_leftRows.map Grid.ofRows
private theorem box12112_29_gram998_left_eq : splitChild? row12112Orientation.signs box12112_29_gram988_right 0 0 2 8 (-108078129635757) false = box12112_29_gram998_left := by decide +kernel

private def box12112_29_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram988_right 0 0 2 8 (-108078129635757) true).map Grid.toRows)
private def box12112_29_gram998_right : Option (Grid 12) := box12112_29_gram998_rightRows.map Grid.ofRows
private theorem box12112_29_gram998_right_eq : splitChild? row12112Orientation.signs box12112_29_gram988_right 0 0 2 8 (-108078129635757) true = box12112_29_gram998_right := by decide +kernel

private def box12112_29_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram998_left.bind (run row12112Orientation.signs 2 0x72857283))).map Grid.toRows)
private def box12112_29_gram999_run0 : Option (Grid 12) := box12112_29_gram999_run0Rows.map Grid.ofRows
private theorem box12112_29_gram999_run0_eq : (box12112_29_gram998_left.bind (run row12112Orientation.signs 2 0x72857283)) = box12112_29_gram999_run0 := by decide +kernel

private theorem box12112_29_gram999_run : box12112_29_gram998_left.bind (run row12112Orientation.signs 2 0x72857283) = box12112_29_gram999_run0 :=
  box12112_29_gram999_run0_eq

private def box12112_29_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram999_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram999_left : Option (Grid 12) := box12112_29_gram999_leftRows.map Grid.ofRows
private theorem box12112_29_gram999_left_eq : splitChild? row12112Orientation.signs box12112_29_gram999_run0 0 0 2 3 (84694768548971) false = box12112_29_gram999_left := by decide +kernel

private def box12112_29_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram999_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram999_right : Option (Grid 12) := box12112_29_gram999_rightRows.map Grid.ofRows
private theorem box12112_29_gram999_right_eq : splitChild? row12112Orientation.signs box12112_29_gram999_run0 0 0 2 3 (84694768548971) true = box12112_29_gram999_right := by decide +kernel

private def box12112_29_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram999_left.bind (run row12112Orientation.signs 17 0x61946430406340314321439142514210918393628152813261325132603292712130))).map Grid.toRows)
private def box12112_29_gram1000_run0 : Option (Grid 12) := box12112_29_gram1000_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1000_run0_eq : (box12112_29_gram999_left.bind (run row12112Orientation.signs 17 0x61946430406340314321439142514210918393628152813261325132603292712130)) = box12112_29_gram1000_run0 := by decide +kernel

private theorem box12112_29_gram1000_run : box12112_29_gram999_left.bind (run row12112Orientation.signs 17 0x61946430406340314321439142514210918393628152813261325132603292712130) = box12112_29_gram1000_run0 :=
  box12112_29_gram1000_run0_eq

def box12112_29_gram1000 : Tree 12 := .close 17 0x61946430406340314321439142514210918393628152813261325132603292712130
private theorem box12112_29_gram1000_checked : box12112_29_gram1000.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram999_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1000_run (by decide +kernel)

private def box12112_29_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram999_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132613260329271))).map Grid.toRows)
private def box12112_29_gram1001_run0 : Option (Grid 12) := box12112_29_gram1001_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1001_run0_eq : (box12112_29_gram999_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132613260329271)) = box12112_29_gram1001_run0 := by decide +kernel

private theorem box12112_29_gram1001_run : box12112_29_gram999_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132613260329271) = box12112_29_gram1001_run0 :=
  box12112_29_gram1001_run0_eq

def box12112_29_gram1001 : Tree 12 := .close 13 0x6194643040314321439142109183425393628132613260329271
private theorem box12112_29_gram1001_checked : box12112_29_gram1001.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram999_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1001_run (by decide +kernel)

def box12112_29_gram999 : Tree 12 := .split 2 0x72857283 2 3 (84694768548971) box12112_29_gram1000 box12112_29_gram1001
private theorem box12112_29_gram999_checked : box12112_29_gram999.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram998_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram999_run box12112_29_gram999_left_eq box12112_29_gram999_right_eq box12112_29_gram1000_checked box12112_29_gram1001_checked

private def box12112_29_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram998_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_29_gram1002_run0 : Option (Grid 12) := box12112_29_gram1002_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1002_run0_eq : (box12112_29_gram998_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_29_gram1002_run0 := by decide +kernel

private theorem box12112_29_gram1002_run : box12112_29_gram998_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_29_gram1002_run0 :=
  box12112_29_gram1002_run0_eq

private def box12112_29_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1002_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram1002_left : Option (Grid 12) := box12112_29_gram1002_leftRows.map Grid.ofRows
private theorem box12112_29_gram1002_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1002_run0 0 0 2 3 (84694768548971) false = box12112_29_gram1002_left := by decide +kernel

private def box12112_29_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1002_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram1002_right : Option (Grid 12) := box12112_29_gram1002_rightRows.map Grid.ofRows
private theorem box12112_29_gram1002_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1002_run0 0 0 2 3 (84694768548971) true = box12112_29_gram1002_right := by decide +kernel

private def box12112_29_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1002_left.bind (run row12112Orientation.signs 32 0xb142b432b13242818431432142a5b1a5a285a18243815461a251425154969586a8b5a194b863b563b26391825182b372863281328173b263b3728652653271327283b2635382613251322130))).map Grid.toRows)
private def box12112_29_gram1003_run0 : Option (Grid 12) := box12112_29_gram1003_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1003_run0_eq : (box12112_29_gram1002_left.bind (run row12112Orientation.signs 32 0xb142b432b13242818431432142a5b1a5a285a18243815461a251425154969586a8b5a194b863b563b26391825182b372863281328173b263b3728652653271327283b2635382613251322130)) = box12112_29_gram1003_run0 := by decide +kernel

private def box12112_29_gram1003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1003_run0.bind (run row12112Orientation.signs 6 0xb142b432b132428184314321))).map Grid.toRows)
private def box12112_29_gram1003_run32 : Option (Grid 12) := box12112_29_gram1003_run32Rows.map Grid.ofRows
private theorem box12112_29_gram1003_run32_eq : (box12112_29_gram1003_run0.bind (run row12112Orientation.signs 6 0xb142b432b132428184314321)) = box12112_29_gram1003_run32 := by decide +kernel

private theorem box12112_29_gram1003_run : box12112_29_gram1002_left.bind (run row12112Orientation.signs 38 0xb142b432b13242818431432142a5b1a5a285a18243815461a251425154969586a8b5a194b863b563b26391825182b372863281328173b263b3728652653271327283b2635382613251322130) = box12112_29_gram1003_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb142b432b13242818431432142a5b1a5a285a18243815461a251425154969586a8b5a194b863b563b26391825182b372863281328173b263b3728652653271327283b2635382613251322130 box12112_29_gram1003_run0_eq (box12112_29_gram1003_run32_eq)

def box12112_29_gram1003 : Tree 12 := .close 38 0xb142b432b13242818431432142a5b1a5a285a18243815461a251425154969586a8b5a194b863b563b26391825182b372863281328173b263b3728652653271327283b2635382613251322130
private theorem box12112_29_gram1003_checked : box12112_29_gram1003.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1002_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1003_run (by decide +kernel)

private def box12112_29_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1002_right.bind (run row12112Orientation.signs 6 0x728592717521728381322130))).map Grid.toRows)
private def box12112_29_gram1004_run0 : Option (Grid 12) := box12112_29_gram1004_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1004_run0_eq : (box12112_29_gram1002_right.bind (run row12112Orientation.signs 6 0x728592717521728381322130)) = box12112_29_gram1004_run0 := by decide +kernel

private theorem box12112_29_gram1004_run : box12112_29_gram1002_right.bind (run row12112Orientation.signs 6 0x728592717521728381322130) = box12112_29_gram1004_run0 :=
  box12112_29_gram1004_run0_eq

private def box12112_29_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1004_run0 0 0 3 6 (39001679325525) false).map Grid.toRows)
private def box12112_29_gram1004_left : Option (Grid 12) := box12112_29_gram1004_leftRows.map Grid.ofRows
private theorem box12112_29_gram1004_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1004_run0 0 0 3 6 (39001679325525) false = box12112_29_gram1004_left := by decide +kernel

private def box12112_29_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1004_run0 0 0 3 6 (39001679325525) true).map Grid.toRows)
private def box12112_29_gram1004_right : Option (Grid 12) := box12112_29_gram1004_rightRows.map Grid.ofRows
private theorem box12112_29_gram1004_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1004_run0 0 0 3 6 (39001679325525) true = box12112_29_gram1004_right := by decide +kernel

private def box12112_29_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1004_left.bind (run row12112Orientation.signs 12 0x936243919071926191837063936290628632763261326032))).map Grid.toRows)
private def box12112_29_gram1005_run0 : Option (Grid 12) := box12112_29_gram1005_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1005_run0_eq : (box12112_29_gram1004_left.bind (run row12112Orientation.signs 12 0x936243919071926191837063936290628632763261326032)) = box12112_29_gram1005_run0 := by decide +kernel

private theorem box12112_29_gram1005_run : box12112_29_gram1004_left.bind (run row12112Orientation.signs 12 0x936243919071926191837063936290628632763261326032) = box12112_29_gram1005_run0 :=
  box12112_29_gram1005_run0_eq

private def box12112_29_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1005_run0 0 0 2 8 (-102453057852049) false).map Grid.toRows)
private def box12112_29_gram1005_left : Option (Grid 12) := box12112_29_gram1005_leftRows.map Grid.ofRows
private theorem box12112_29_gram1005_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1005_run0 0 0 2 8 (-102453057852049) false = box12112_29_gram1005_left := by decide +kernel

private def box12112_29_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1005_run0 0 0 2 8 (-102453057852049) true).map Grid.toRows)
private def box12112_29_gram1005_right : Option (Grid 12) := box12112_29_gram1005_rightRows.map Grid.ofRows
private theorem box12112_29_gram1005_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1005_run0 0 0 2 8 (-102453057852049) true = box12112_29_gram1005_right := by decide +kernel

private def box12112_29_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1005_left.bind (run row12112Orientation.signs 8 0x61946430403143214210439191838132))).map Grid.toRows)
private def box12112_29_gram1006_run0 : Option (Grid 12) := box12112_29_gram1006_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1006_run0_eq : (box12112_29_gram1005_left.bind (run row12112Orientation.signs 8 0x61946430403143214210439191838132)) = box12112_29_gram1006_run0 := by decide +kernel

private theorem box12112_29_gram1006_run : box12112_29_gram1005_left.bind (run row12112Orientation.signs 8 0x61946430403143214210439191838132) = box12112_29_gram1006_run0 :=
  box12112_29_gram1006_run0_eq

def box12112_29_gram1006 : Tree 12 := .close 8 0x61946430403143214210439191838132
private theorem box12112_29_gram1006_checked : box12112_29_gram1006.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1005_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1006_run (by decide +kernel)

private def box12112_29_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1005_right.bind (run row12112Orientation.signs 12 0x619464816480816380638453538286328132439140318690))).map Grid.toRows)
private def box12112_29_gram1007_run0 : Option (Grid 12) := box12112_29_gram1007_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1007_run0_eq : (box12112_29_gram1005_right.bind (run row12112Orientation.signs 12 0x619464816480816380638453538286328132439140318690)) = box12112_29_gram1007_run0 := by decide +kernel

private theorem box12112_29_gram1007_run : box12112_29_gram1005_right.bind (run row12112Orientation.signs 12 0x619464816480816380638453538286328132439140318690) = box12112_29_gram1007_run0 :=
  box12112_29_gram1007_run0_eq

def box12112_29_gram1007 : Tree 12 := .close 12 0x619464816480816380638453538286328132439140318690
private theorem box12112_29_gram1007_checked : box12112_29_gram1007.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1005_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1007_run (by decide +kernel)

def box12112_29_gram1005 : Tree 12 := .split 12 0x936243919071926191837063936290628632763261326032 2 8 (-102453057852049) box12112_29_gram1006 box12112_29_gram1007
private theorem box12112_29_gram1005_checked : box12112_29_gram1005.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1004_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1005_run box12112_29_gram1005_left_eq box12112_29_gram1005_right_eq box12112_29_gram1006_checked box12112_29_gram1007_checked

private def box12112_29_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1004_right.bind (run row12112Orientation.signs 9 0x421040314391936292619183936261326032))).map Grid.toRows)
private def box12112_29_gram1008_run0 : Option (Grid 12) := box12112_29_gram1008_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1008_run0_eq : (box12112_29_gram1004_right.bind (run row12112Orientation.signs 9 0x421040314391936292619183936261326032)) = box12112_29_gram1008_run0 := by decide +kernel

private theorem box12112_29_gram1008_run : box12112_29_gram1004_right.bind (run row12112Orientation.signs 9 0x421040314391936292619183936261326032) = box12112_29_gram1008_run0 :=
  box12112_29_gram1008_run0_eq

private def box12112_29_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1008_run0 0 0 2 8 (-102453057852049) false).map Grid.toRows)
private def box12112_29_gram1008_left : Option (Grid 12) := box12112_29_gram1008_leftRows.map Grid.ofRows
private theorem box12112_29_gram1008_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1008_run0 0 0 2 8 (-102453057852049) false = box12112_29_gram1008_left := by decide +kernel

private def box12112_29_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1008_run0 0 0 2 8 (-102453057852049) true).map Grid.toRows)
private def box12112_29_gram1008_right : Option (Grid 12) := box12112_29_gram1008_rightRows.map Grid.ofRows
private theorem box12112_29_gram1008_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1008_run0 0 0 2 8 (-102453057852049) true = box12112_29_gram1008_right := by decide +kernel

private def box12112_29_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1008_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_29_gram1009_run0 : Option (Grid 12) := box12112_29_gram1009_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1009_run0_eq : (box12112_29_gram1008_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_29_gram1009_run0 := by decide +kernel

private theorem box12112_29_gram1009_run : box12112_29_gram1008_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_29_gram1009_run0 :=
  box12112_29_gram1009_run0_eq

def box12112_29_gram1009 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_29_gram1009_checked : box12112_29_gram1009.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1008_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1009_run (by decide +kernel)

private def box12112_29_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1008_right.bind (run row12112Orientation.signs 10 0x6321619464838673845376324321428572835382))).map Grid.toRows)
private def box12112_29_gram1010_run0 : Option (Grid 12) := box12112_29_gram1010_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1010_run0_eq : (box12112_29_gram1008_right.bind (run row12112Orientation.signs 10 0x6321619464838673845376324321428572835382)) = box12112_29_gram1010_run0 := by decide +kernel

private theorem box12112_29_gram1010_run : box12112_29_gram1008_right.bind (run row12112Orientation.signs 10 0x6321619464838673845376324321428572835382) = box12112_29_gram1010_run0 :=
  box12112_29_gram1010_run0_eq

def box12112_29_gram1010 : Tree 12 := .close 10 0x6321619464838673845376324321428572835382
private theorem box12112_29_gram1010_checked : box12112_29_gram1010.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1008_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1010_run (by decide +kernel)

def box12112_29_gram1008 : Tree 12 := .split 9 0x421040314391936292619183936261326032 2 8 (-102453057852049) box12112_29_gram1009 box12112_29_gram1010
private theorem box12112_29_gram1008_checked : box12112_29_gram1008.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1004_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1008_run box12112_29_gram1008_left_eq box12112_29_gram1008_right_eq box12112_29_gram1009_checked box12112_29_gram1010_checked

def box12112_29_gram1004 : Tree 12 := .split 6 0x728592717521728381322130 3 6 (39001679325525) box12112_29_gram1005 box12112_29_gram1008
private theorem box12112_29_gram1004_checked : box12112_29_gram1004.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1002_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1004_run box12112_29_gram1004_left_eq box12112_29_gram1004_right_eq box12112_29_gram1005_checked box12112_29_gram1008_checked

def box12112_29_gram1002 : Tree 12 := .split 1 0x7285 2 3 (84694768548971) box12112_29_gram1003 box12112_29_gram1004
private theorem box12112_29_gram1002_checked : box12112_29_gram1002.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram998_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1002_run box12112_29_gram1002_left_eq box12112_29_gram1002_right_eq box12112_29_gram1003_checked box12112_29_gram1004_checked

def box12112_29_gram998 : Tree 12 := .split 0 0x0 2 8 (-108078129635757) box12112_29_gram999 box12112_29_gram1002
private theorem box12112_29_gram998_checked : box12112_29_gram998.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram988_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram998_run box12112_29_gram998_left_eq box12112_29_gram998_right_eq box12112_29_gram999_checked box12112_29_gram1002_checked

def box12112_29_gram988 : Tree 12 := .split 7 0x9271752172838132513272302130 3 6 (33128308897353) box12112_29_gram989 box12112_29_gram998
private theorem box12112_29_gram988_checked : box12112_29_gram988.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram976_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram988_run box12112_29_gram988_left_eq box12112_29_gram988_right_eq box12112_29_gram989_checked box12112_29_gram998_checked

def box12112_29_gram976 : Tree 12 := .split 0 0x0 2 3 (76785105136809) box12112_29_gram977 box12112_29_gram988
private theorem box12112_29_gram976_checked : box12112_29_gram976.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram975_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram976_run box12112_29_gram976_left_eq box12112_29_gram976_right_eq box12112_29_gram977_checked box12112_29_gram988_checked

private def box12112_29_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram975_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_29_gram1011_run0 : Option (Grid 12) := box12112_29_gram1011_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1011_run0_eq : (box12112_29_gram975_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_29_gram1011_run0 := by decide +kernel

private theorem box12112_29_gram1011_run : box12112_29_gram975_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_29_gram1011_run0 :=
  box12112_29_gram1011_run0_eq

private def box12112_29_gram1011_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1011_run0 0 0 2 3 (76785105136809) false).map Grid.toRows)
private def box12112_29_gram1011_left : Option (Grid 12) := box12112_29_gram1011_leftRows.map Grid.ofRows
private theorem box12112_29_gram1011_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1011_run0 0 0 2 3 (76785105136809) false = box12112_29_gram1011_left := by decide +kernel

private def box12112_29_gram1011_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1011_run0 0 0 2 3 (76785105136809) true).map Grid.toRows)
private def box12112_29_gram1011_right : Option (Grid 12) := box12112_29_gram1011_rightRows.map Grid.ofRows
private theorem box12112_29_gram1011_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1011_run0 0 0 2 3 (76785105136809) true = box12112_29_gram1011_right := by decide +kernel

private def box12112_29_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1011_left.bind (run row12112Orientation.signs 22 0x8142428184614251213054969586328651868465816361828632653263825382865265328132613251322130))).map Grid.toRows)
private def box12112_29_gram1012_run0 : Option (Grid 12) := box12112_29_gram1012_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1012_run0_eq : (box12112_29_gram1011_left.bind (run row12112Orientation.signs 22 0x8142428184614251213054969586328651868465816361828632653263825382865265328132613251322130)) = box12112_29_gram1012_run0 := by decide +kernel

private theorem box12112_29_gram1012_run : box12112_29_gram1011_left.bind (run row12112Orientation.signs 22 0x8142428184614251213054969586328651868465816361828632653263825382865265328132613251322130) = box12112_29_gram1012_run0 :=
  box12112_29_gram1012_run0_eq

def box12112_29_gram1012 : Tree 12 := .close 22 0x8142428184614251213054969586328651868465816361828632653263825382865265328132613251322130
private theorem box12112_29_gram1012_checked : box12112_29_gram1012.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1011_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1012_run (by decide +kernel)

private def box12112_29_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1011_right.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_29_gram1013_run0 : Option (Grid 12) := box12112_29_gram1013_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1013_run0_eq : (box12112_29_gram1011_right.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_29_gram1013_run0 := by decide +kernel

private theorem box12112_29_gram1013_run : box12112_29_gram1011_right.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_29_gram1013_run0 :=
  box12112_29_gram1013_run0_eq

private def box12112_29_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1013_run0 0 0 3 6 (33128308897353) false).map Grid.toRows)
private def box12112_29_gram1013_left : Option (Grid 12) := box12112_29_gram1013_leftRows.map Grid.ofRows
private theorem box12112_29_gram1013_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1013_run0 0 0 3 6 (33128308897353) false = box12112_29_gram1013_left := by decide +kernel

private def box12112_29_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1013_run0 0 0 3 6 (33128308897353) true).map Grid.toRows)
private def box12112_29_gram1013_right : Option (Grid 12) := box12112_29_gram1013_rightRows.map Grid.ofRows
private theorem box12112_29_gram1013_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1013_run0 0 0 3 6 (33128308897353) true = box12112_29_gram1013_right := by decide +kernel

private def box12112_29_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1013_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_29_gram1014_run0 : Option (Grid 12) := box12112_29_gram1014_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1014_run0_eq : (box12112_29_gram1013_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_29_gram1014_run0 := by decide +kernel

private theorem box12112_29_gram1014_run : box12112_29_gram1013_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_29_gram1014_run0 :=
  box12112_29_gram1014_run0_eq

private def box12112_29_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1014_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram1014_left : Option (Grid 12) := box12112_29_gram1014_leftRows.map Grid.ofRows
private theorem box12112_29_gram1014_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1014_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram1014_left := by decide +kernel

private def box12112_29_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1014_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram1014_right : Option (Grid 12) := box12112_29_gram1014_rightRows.map Grid.ofRows
private theorem box12112_29_gram1014_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1014_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram1014_right := by decide +kernel

private def box12112_29_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1014_left.bind (run row12112Orientation.signs 15 0x549695826582863292717231918286526532813292718130728353828032))).map Grid.toRows)
private def box12112_29_gram1015_run0 : Option (Grid 12) := box12112_29_gram1015_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1015_run0_eq : (box12112_29_gram1014_left.bind (run row12112Orientation.signs 15 0x549695826582863292717231918286526532813292718130728353828032)) = box12112_29_gram1015_run0 := by decide +kernel

private theorem box12112_29_gram1015_run : box12112_29_gram1014_left.bind (run row12112Orientation.signs 15 0x549695826582863292717231918286526532813292718130728353828032) = box12112_29_gram1015_run0 :=
  box12112_29_gram1015_run0_eq

private def box12112_29_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1015_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram1015_left : Option (Grid 12) := box12112_29_gram1015_leftRows.map Grid.ofRows
private theorem box12112_29_gram1015_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1015_run0 0 0 2 3 (84694768548971) false = box12112_29_gram1015_left := by decide +kernel

private def box12112_29_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1015_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram1015_right : Option (Grid 12) := box12112_29_gram1015_rightRows.map Grid.ofRows
private theorem box12112_29_gram1015_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1015_run0 0 0 2 3 (84694768548971) true = box12112_29_gram1015_right := by decide +kernel

private def box12112_29_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1015_left.bind (run row12112Orientation.signs 17 0x54324381428184615461425154969586846565825182863265328132613251322130))).map Grid.toRows)
private def box12112_29_gram1016_run0 : Option (Grid 12) := box12112_29_gram1016_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1016_run0_eq : (box12112_29_gram1015_left.bind (run row12112Orientation.signs 17 0x54324381428184615461425154969586846565825182863265328132613251322130)) = box12112_29_gram1016_run0 := by decide +kernel

private theorem box12112_29_gram1016_run : box12112_29_gram1015_left.bind (run row12112Orientation.signs 17 0x54324381428184615461425154969586846565825182863265328132613251322130) = box12112_29_gram1016_run0 :=
  box12112_29_gram1016_run0_eq

def box12112_29_gram1016 : Tree 12 := .close 17 0x54324381428184615461425154969586846565825182863265328132613251322130
private theorem box12112_29_gram1016_checked : box12112_29_gram1016.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1015_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1016_run (by decide +kernel)

private def box12112_29_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1015_right.bind (run row12112Orientation.signs 20 0x54324381428184615461425186418431432143104210549695865182653281326132513240212130))).map Grid.toRows)
private def box12112_29_gram1017_run0 : Option (Grid 12) := box12112_29_gram1017_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1017_run0_eq : (box12112_29_gram1015_right.bind (run row12112Orientation.signs 20 0x54324381428184615461425186418431432143104210549695865182653281326132513240212130)) = box12112_29_gram1017_run0 := by decide +kernel

private theorem box12112_29_gram1017_run : box12112_29_gram1015_right.bind (run row12112Orientation.signs 20 0x54324381428184615461425186418431432143104210549695865182653281326132513240212130) = box12112_29_gram1017_run0 :=
  box12112_29_gram1017_run0_eq

def box12112_29_gram1017 : Tree 12 := .close 20 0x54324381428184615461425186418431432143104210549695865182653281326132513240212130
private theorem box12112_29_gram1017_checked : box12112_29_gram1017.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1015_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1017_run (by decide +kernel)

def box12112_29_gram1015 : Tree 12 := .split 15 0x549695826582863292717231918286526532813292718130728353828032 2 3 (84694768548971) box12112_29_gram1016 box12112_29_gram1017
private theorem box12112_29_gram1015_checked : box12112_29_gram1015.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1014_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1015_run box12112_29_gram1015_left_eq box12112_29_gram1015_right_eq box12112_29_gram1016_checked box12112_29_gram1017_checked

private def box12112_29_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1014_right.bind (run row12112Orientation.signs 12 0x814242818461425154969586846565826182518286328132))).map Grid.toRows)
private def box12112_29_gram1018_run0 : Option (Grid 12) := box12112_29_gram1018_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1018_run0_eq : (box12112_29_gram1014_right.bind (run row12112Orientation.signs 12 0x814242818461425154969586846565826182518286328132)) = box12112_29_gram1018_run0 := by decide +kernel

private theorem box12112_29_gram1018_run : box12112_29_gram1014_right.bind (run row12112Orientation.signs 12 0x814242818461425154969586846565826182518286328132) = box12112_29_gram1018_run0 :=
  box12112_29_gram1018_run0_eq

def box12112_29_gram1018 : Tree 12 := .close 12 0x814242818461425154969586846565826182518286328132
private theorem box12112_29_gram1018_checked : box12112_29_gram1018.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1014_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1018_run (by decide +kernel)

def box12112_29_gram1014 : Tree 12 := .split 1 0x6132 2 8 (-85577842500924) box12112_29_gram1015 box12112_29_gram1018
private theorem box12112_29_gram1014_checked : box12112_29_gram1014.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1013_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1014_run box12112_29_gram1014_left_eq box12112_29_gram1014_right_eq box12112_29_gram1015_checked box12112_29_gram1018_checked

private def box12112_29_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1013_right.bind (run row12112Orientation.signs 6 0x72637683b163865265326132))).map Grid.toRows)
private def box12112_29_gram1019_run0 : Option (Grid 12) := box12112_29_gram1019_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1019_run0_eq : (box12112_29_gram1013_right.bind (run row12112Orientation.signs 6 0x72637683b163865265326132)) = box12112_29_gram1019_run0 := by decide +kernel

private theorem box12112_29_gram1019_run : box12112_29_gram1013_right.bind (run row12112Orientation.signs 6 0x72637683b163865265326132) = box12112_29_gram1019_run0 :=
  box12112_29_gram1019_run0_eq

private def box12112_29_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1019_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram1019_left : Option (Grid 12) := box12112_29_gram1019_leftRows.map Grid.ofRows
private theorem box12112_29_gram1019_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1019_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram1019_left := by decide +kernel

private def box12112_29_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1019_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram1019_right : Option (Grid 12) := box12112_29_gram1019_rightRows.map Grid.ofRows
private theorem box12112_29_gram1019_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1019_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram1019_right := by decide +kernel

private def box12112_29_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1019_left.bind (run row12112Orientation.signs 19 0xb263b372b2639182549695869286b37676837283863272815182865265328132813053828032))).map Grid.toRows)
private def box12112_29_gram1020_run0 : Option (Grid 12) := box12112_29_gram1020_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1020_run0_eq : (box12112_29_gram1019_left.bind (run row12112Orientation.signs 19 0xb263b372b2639182549695869286b37676837283863272815182865265328132813053828032)) = box12112_29_gram1020_run0 := by decide +kernel

private theorem box12112_29_gram1020_run : box12112_29_gram1019_left.bind (run row12112Orientation.signs 19 0xb263b372b2639182549695869286b37676837283863272815182865265328132813053828032) = box12112_29_gram1020_run0 :=
  box12112_29_gram1020_run0_eq

private def box12112_29_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1020_run0 0 0 2 3 (84694768548971) false).map Grid.toRows)
private def box12112_29_gram1020_left : Option (Grid 12) := box12112_29_gram1020_leftRows.map Grid.ofRows
private theorem box12112_29_gram1020_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1020_run0 0 0 2 3 (84694768548971) false = box12112_29_gram1020_left := by decide +kernel

private def box12112_29_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1020_run0 0 0 2 3 (84694768548971) true).map Grid.toRows)
private def box12112_29_gram1020_right : Option (Grid 12) := box12112_29_gram1020_rightRows.map Grid.ofRows
private theorem box12112_29_gram1020_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1020_run0 0 0 2 3 (84694768548971) true = box12112_29_gram1020_right := by decide +kernel

private def box12112_29_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1020_left.bind (run row12112Orientation.signs 20 0x21b7b1a5a19472837183b563b26372638163658253825182b372b172916286328132613251322130))).map Grid.toRows)
private def box12112_29_gram1021_run0 : Option (Grid 12) := box12112_29_gram1021_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1021_run0_eq : (box12112_29_gram1020_left.bind (run row12112Orientation.signs 20 0x21b7b1a5a19472837183b563b26372638163658253825182b372b172916286328132613251322130)) = box12112_29_gram1021_run0 := by decide +kernel

private theorem box12112_29_gram1021_run : box12112_29_gram1020_left.bind (run row12112Orientation.signs 20 0x21b7b1a5a19472837183b563b26372638163658253825182b372b172916286328132613251322130) = box12112_29_gram1021_run0 :=
  box12112_29_gram1021_run0_eq

def box12112_29_gram1021 : Tree 12 := .close 20 0x21b7b1a5a19472837183b563b26372638163658253825182b372b172916286328132613251322130
private theorem box12112_29_gram1021_checked : box12112_29_gram1021.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1020_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1021_run (by decide +kernel)

private def box12112_29_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1020_right.bind (run row12112Orientation.signs 15 0x543243814281846154614251843143214310813261325132425140212130))).map Grid.toRows)
private def box12112_29_gram1022_run0 : Option (Grid 12) := box12112_29_gram1022_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1022_run0_eq : (box12112_29_gram1020_right.bind (run row12112Orientation.signs 15 0x543243814281846154614251843143214310813261325132425140212130)) = box12112_29_gram1022_run0 := by decide +kernel

private theorem box12112_29_gram1022_run : box12112_29_gram1020_right.bind (run row12112Orientation.signs 15 0x543243814281846154614251843143214310813261325132425140212130) = box12112_29_gram1022_run0 :=
  box12112_29_gram1022_run0_eq

def box12112_29_gram1022 : Tree 12 := .close 15 0x543243814281846154614251843143214310813261325132425140212130
private theorem box12112_29_gram1022_checked : box12112_29_gram1022.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1020_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1022_run (by decide +kernel)

def box12112_29_gram1020 : Tree 12 := .split 19 0xb263b372b2639182549695869286b37676837283863272815182865265328132813053828032 2 3 (84694768548971) box12112_29_gram1021 box12112_29_gram1022
private theorem box12112_29_gram1020_checked : box12112_29_gram1020.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1019_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1020_run box12112_29_gram1020_left_eq box12112_29_gram1020_right_eq box12112_29_gram1021_checked box12112_29_gram1022_checked

private def box12112_29_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1019_right.bind (run row12112Orientation.signs 14 0x82418421213042989286328642858465816365826382618286328132))).map Grid.toRows)
private def box12112_29_gram1023_run0 : Option (Grid 12) := box12112_29_gram1023_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1023_run0_eq : (box12112_29_gram1019_right.bind (run row12112Orientation.signs 14 0x82418421213042989286328642858465816365826382618286328132)) = box12112_29_gram1023_run0 := by decide +kernel

private theorem box12112_29_gram1023_run : box12112_29_gram1019_right.bind (run row12112Orientation.signs 14 0x82418421213042989286328642858465816365826382618286328132) = box12112_29_gram1023_run0 :=
  box12112_29_gram1023_run0_eq

def box12112_29_gram1023 : Tree 12 := .close 14 0x82418421213042989286328642858465816365826382618286328132
private theorem box12112_29_gram1023_checked : box12112_29_gram1023.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1019_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1023_run (by decide +kernel)

def box12112_29_gram1019 : Tree 12 := .split 6 0x72637683b163865265326132 2 8 (-85577842500924) box12112_29_gram1020 box12112_29_gram1023
private theorem box12112_29_gram1019_checked : box12112_29_gram1019.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1013_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1019_run box12112_29_gram1019_left_eq box12112_29_gram1019_right_eq box12112_29_gram1020_checked box12112_29_gram1023_checked

def box12112_29_gram1013 : Tree 12 := .split 3 0x865265322130 3 6 (33128308897353) box12112_29_gram1014 box12112_29_gram1019
private theorem box12112_29_gram1013_checked : box12112_29_gram1013.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1011_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1013_run box12112_29_gram1013_left_eq box12112_29_gram1013_right_eq box12112_29_gram1014_checked box12112_29_gram1019_checked

def box12112_29_gram1011 : Tree 12 := .split 1 0x4285 2 3 (76785105136809) box12112_29_gram1012 box12112_29_gram1013
private theorem box12112_29_gram1011_checked : box12112_29_gram1011.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram975_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1011_run box12112_29_gram1011_left_eq box12112_29_gram1011_right_eq box12112_29_gram1012_checked box12112_29_gram1013_checked

def box12112_29_gram975 : Tree 12 := .split 4 0x5120506365326032 2 8 (-96827986068340) box12112_29_gram976 box12112_29_gram1011
theorem box12112_29_gram975_checked : box12112_29_gram975.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram974_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram975_run box12112_29_gram975_left_eq box12112_29_gram975_right_eq box12112_29_gram976_checked box12112_29_gram1011_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
