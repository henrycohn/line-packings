module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box16.Bounds

/-! # Gram checks for row 12112 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_16_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram275_right.bind (run row12112Orientation.signs 15 0x321021304210321021303210213032102130321021303210425372302130))).map Grid.toRows)
private def box12112_16_gram399_run0 : Option (Grid 12) := box12112_16_gram399_run0Rows.map Grid.ofRows
private theorem box12112_16_gram399_run0_eq : (box12112_16_gram275_right.bind (run row12112Orientation.signs 15 0x321021304210321021303210213032102130321021303210425372302130)) = box12112_16_gram399_run0 := by decide +kernel

private theorem box12112_16_gram399_run : box12112_16_gram275_right.bind (run row12112Orientation.signs 15 0x321021304210321021303210213032102130321021303210425372302130) = box12112_16_gram399_run0 :=
  box12112_16_gram399_run0_eq

private def box12112_16_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram399_run0 0 0 3 6 (-31771221090158) false).map Grid.toRows)
private def box12112_16_gram399_left : Option (Grid 12) := box12112_16_gram399_leftRows.map Grid.ofRows
private theorem box12112_16_gram399_left_eq : splitChild? row12112Orientation.signs box12112_16_gram399_run0 0 0 3 6 (-31771221090158) false = box12112_16_gram399_left := by decide +kernel

private def box12112_16_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram399_run0 0 0 3 6 (-31771221090158) true).map Grid.toRows)
private def box12112_16_gram399_right : Option (Grid 12) := box12112_16_gram399_rightRows.map Grid.ofRows
private theorem box12112_16_gram399_right_eq : splitChild? row12112Orientation.signs box12112_16_gram399_run0 0 0 3 6 (-31771221090158) true = box12112_16_gram399_right := by decide +kernel

private theorem box12112_16_gram400_run : box12112_16_gram399_left.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram399_left :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram399_left

private def box12112_16_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram399_left 0 0 2 8 (-68405297885430) false).map Grid.toRows)
private def box12112_16_gram400_left : Option (Grid 12) := box12112_16_gram400_leftRows.map Grid.ofRows
private theorem box12112_16_gram400_left_eq : splitChild? row12112Orientation.signs box12112_16_gram399_left 0 0 2 8 (-68405297885430) false = box12112_16_gram400_left := by decide +kernel

private def box12112_16_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram399_left 0 0 2 8 (-68405297885430) true).map Grid.toRows)
private def box12112_16_gram400_right : Option (Grid 12) := box12112_16_gram400_rightRows.map Grid.ofRows
private theorem box12112_16_gram400_right_eq : splitChild? row12112Orientation.signs box12112_16_gram399_left 0 0 2 8 (-68405297885430) true = box12112_16_gram400_right := by decide +kernel

private def box12112_16_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram400_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_16_gram401_run0 : Option (Grid 12) := box12112_16_gram401_run0Rows.map Grid.ofRows
private theorem box12112_16_gram401_run0_eq : (box12112_16_gram400_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_16_gram401_run0 := by decide +kernel

private theorem box12112_16_gram401_run : box12112_16_gram400_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_16_gram401_run0 :=
  box12112_16_gram401_run0_eq

private def box12112_16_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram401_run0 0 0 3 6 (-55621170595784) false).map Grid.toRows)
private def box12112_16_gram401_left : Option (Grid 12) := box12112_16_gram401_leftRows.map Grid.ofRows
private theorem box12112_16_gram401_left_eq : splitChild? row12112Orientation.signs box12112_16_gram401_run0 0 0 3 6 (-55621170595784) false = box12112_16_gram401_left := by decide +kernel

private def box12112_16_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram401_run0 0 0 3 6 (-55621170595784) true).map Grid.toRows)
private def box12112_16_gram401_right : Option (Grid 12) := box12112_16_gram401_rightRows.map Grid.ofRows
private theorem box12112_16_gram401_right_eq : splitChild? row12112Orientation.signs box12112_16_gram401_run0 0 0 3 6 (-55621170595784) true = box12112_16_gram401_right := by decide +kernel

private def box12112_16_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram401_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_16_gram402_run0 : Option (Grid 12) := box12112_16_gram402_run0Rows.map Grid.ofRows
private theorem box12112_16_gram402_run0_eq : (box12112_16_gram401_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_16_gram402_run0 := by decide +kernel

private theorem box12112_16_gram402_run : box12112_16_gram401_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_16_gram402_run0 :=
  box12112_16_gram402_run0_eq

def box12112_16_gram402 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_16_gram402_checked : box12112_16_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram401_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram402_run (by decide +kernel)

private def box12112_16_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram401_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_16_gram403_run0 : Option (Grid 12) := box12112_16_gram403_run0Rows.map Grid.ofRows
private theorem box12112_16_gram403_run0_eq : (box12112_16_gram401_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_16_gram403_run0 := by decide +kernel

private theorem box12112_16_gram403_run : box12112_16_gram401_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_16_gram403_run0 :=
  box12112_16_gram403_run0_eq

private def box12112_16_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram403_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram403_left : Option (Grid 12) := box12112_16_gram403_leftRows.map Grid.ofRows
private theorem box12112_16_gram403_left_eq : splitChild? row12112Orientation.signs box12112_16_gram403_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram403_left := by decide +kernel

private def box12112_16_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram403_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram403_right : Option (Grid 12) := box12112_16_gram403_rightRows.map Grid.ofRows
private theorem box12112_16_gram403_right_eq : splitChild? row12112Orientation.signs box12112_16_gram403_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram403_right := by decide +kernel

private def box12112_16_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram403_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_16_gram404_run0 : Option (Grid 12) := box12112_16_gram404_run0Rows.map Grid.ofRows
private theorem box12112_16_gram404_run0_eq : (box12112_16_gram403_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_16_gram404_run0 := by decide +kernel

private theorem box12112_16_gram404_run : box12112_16_gram403_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_16_gram404_run0 :=
  box12112_16_gram404_run0_eq

def box12112_16_gram404 : Tree 12 := .close 2 0x82968632
private theorem box12112_16_gram404_checked : box12112_16_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram403_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram404_run (by decide +kernel)

private def box12112_16_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram403_right.bind (run row12112Orientation.signs 27 0x928692858692958295628652927165988296928672839182956286326532829692868632829686328296927191829286728371838132))).map Grid.toRows)
private def box12112_16_gram405_run0 : Option (Grid 12) := box12112_16_gram405_run0Rows.map Grid.ofRows
private theorem box12112_16_gram405_run0_eq : (box12112_16_gram403_right.bind (run row12112Orientation.signs 27 0x928692858692958295628652927165988296928672839182956286326532829692868632829686328296927191829286728371838132)) = box12112_16_gram405_run0 := by decide +kernel

private theorem box12112_16_gram405_run : box12112_16_gram403_right.bind (run row12112Orientation.signs 27 0x928692858692958295628652927165988296928672839182956286326532829692868632829686328296927191829286728371838132) = box12112_16_gram405_run0 :=
  box12112_16_gram405_run0_eq

def box12112_16_gram405 : Tree 12 := .close 27 0x928692858692958295628652927165988296928672839182956286326532829692868632829686328296927191829286728371838132
private theorem box12112_16_gram405_checked : box12112_16_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram403_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram405_run (by decide +kernel)

def box12112_16_gram403 : Tree 12 := .split 2 0x86737263 2 8 (-91492429629099) box12112_16_gram404 box12112_16_gram405
private theorem box12112_16_gram403_checked : box12112_16_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram401_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram403_run box12112_16_gram403_left_eq box12112_16_gram403_right_eq box12112_16_gram404_checked box12112_16_gram405_checked

def box12112_16_gram401 : Tree 12 := .split 3 0x927172838632 3 6 (-55621170595784) box12112_16_gram402 box12112_16_gram403
private theorem box12112_16_gram401_checked : box12112_16_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram400_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram401_run box12112_16_gram401_left_eq box12112_16_gram401_right_eq box12112_16_gram402_checked box12112_16_gram403_checked

private def box12112_16_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram400_right.bind (run row12112Orientation.signs 9 0x432142304320428543818421402142858132))).map Grid.toRows)
private def box12112_16_gram406_run0 : Option (Grid 12) := box12112_16_gram406_run0Rows.map Grid.ofRows
private theorem box12112_16_gram406_run0_eq : (box12112_16_gram400_right.bind (run row12112Orientation.signs 9 0x432142304320428543818421402142858132)) = box12112_16_gram406_run0 := by decide +kernel

private theorem box12112_16_gram406_run : box12112_16_gram400_right.bind (run row12112Orientation.signs 9 0x432142304320428543818421402142858132) = box12112_16_gram406_run0 :=
  box12112_16_gram406_run0_eq

def box12112_16_gram406 : Tree 12 := .close 9 0x432142304320428543818421402142858132
private theorem box12112_16_gram406_checked : box12112_16_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram400_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram406_run (by decide +kernel)

def box12112_16_gram400 : Tree 12 := .split 0 0x0 2 8 (-68405297885430) box12112_16_gram401 box12112_16_gram406
private theorem box12112_16_gram400_checked : box12112_16_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram399_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram400_run box12112_16_gram400_left_eq box12112_16_gram400_right_eq box12112_16_gram401_checked box12112_16_gram406_checked

private def box12112_16_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram399_right.bind (run row12112Orientation.signs 6 0x513250325120506365326032))).map Grid.toRows)
private def box12112_16_gram407_run0 : Option (Grid 12) := box12112_16_gram407_run0Rows.map Grid.ofRows
private theorem box12112_16_gram407_run0_eq : (box12112_16_gram399_right.bind (run row12112Orientation.signs 6 0x513250325120506365326032)) = box12112_16_gram407_run0 := by decide +kernel

private theorem box12112_16_gram407_run : box12112_16_gram399_right.bind (run row12112Orientation.signs 6 0x513250325120506365326032) = box12112_16_gram407_run0 :=
  box12112_16_gram407_run0_eq

private def box12112_16_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram407_run0 0 0 2 8 (-68405297885430) false).map Grid.toRows)
private def box12112_16_gram407_left : Option (Grid 12) := box12112_16_gram407_leftRows.map Grid.ofRows
private theorem box12112_16_gram407_left_eq : splitChild? row12112Orientation.signs box12112_16_gram407_run0 0 0 2 8 (-68405297885430) false = box12112_16_gram407_left := by decide +kernel

private def box12112_16_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram407_run0 0 0 2 8 (-68405297885430) true).map Grid.toRows)
private def box12112_16_gram407_right : Option (Grid 12) := box12112_16_gram407_rightRows.map Grid.ofRows
private theorem box12112_16_gram407_right_eq : splitChild? row12112Orientation.signs box12112_16_gram407_run0 0 0 2 8 (-68405297885430) true = box12112_16_gram407_right := by decide +kernel

private def box12112_16_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram407_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_16_gram408_run0 : Option (Grid 12) := box12112_16_gram408_run0Rows.map Grid.ofRows
private theorem box12112_16_gram408_run0_eq : (box12112_16_gram407_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_16_gram408_run0 := by decide +kernel

private theorem box12112_16_gram408_run : box12112_16_gram407_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_16_gram408_run0 :=
  box12112_16_gram408_run0_eq

private def box12112_16_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram408_run0 0 0 3 6 (-7921271584532) false).map Grid.toRows)
private def box12112_16_gram408_left : Option (Grid 12) := box12112_16_gram408_leftRows.map Grid.ofRows
private theorem box12112_16_gram408_left_eq : splitChild? row12112Orientation.signs box12112_16_gram408_run0 0 0 3 6 (-7921271584532) false = box12112_16_gram408_left := by decide +kernel

private def box12112_16_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram408_run0 0 0 3 6 (-7921271584532) true).map Grid.toRows)
private def box12112_16_gram408_right : Option (Grid 12) := box12112_16_gram408_rightRows.map Grid.ofRows
private theorem box12112_16_gram408_right_eq : splitChild? row12112Orientation.signs box12112_16_gram408_run0 0 0 3 6 (-7921271584532) true = box12112_16_gram408_right := by decide +kernel

private def box12112_16_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram408_left.bind (run row12112Orientation.signs 4 0x9362927172636532))).map Grid.toRows)
private def box12112_16_gram409_run0 : Option (Grid 12) := box12112_16_gram409_run0Rows.map Grid.ofRows
private theorem box12112_16_gram409_run0_eq : (box12112_16_gram408_left.bind (run row12112Orientation.signs 4 0x9362927172636532)) = box12112_16_gram409_run0 := by decide +kernel

private theorem box12112_16_gram409_run : box12112_16_gram408_left.bind (run row12112Orientation.signs 4 0x9362927172636532) = box12112_16_gram409_run0 :=
  box12112_16_gram409_run0_eq

private def box12112_16_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram409_run0 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram409_left : Option (Grid 12) := box12112_16_gram409_leftRows.map Grid.ofRows
private theorem box12112_16_gram409_left_eq : splitChild? row12112Orientation.signs box12112_16_gram409_run0 0 0 2 8 (-91492429629099) false = box12112_16_gram409_left := by decide +kernel

private def box12112_16_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram409_run0 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram409_right : Option (Grid 12) := box12112_16_gram409_rightRows.map Grid.ofRows
private theorem box12112_16_gram409_right_eq : splitChild? row12112Orientation.signs box12112_16_gram409_run0 0 0 2 8 (-91492429629099) true = box12112_16_gram409_right := by decide +kernel

private def box12112_16_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram409_left.bind (run row12112Orientation.signs 14 0x92868695928595829562865265988296956292717283918386328132))).map Grid.toRows)
private def box12112_16_gram410_run0 : Option (Grid 12) := box12112_16_gram410_run0Rows.map Grid.ofRows
private theorem box12112_16_gram410_run0_eq : (box12112_16_gram409_left.bind (run row12112Orientation.signs 14 0x92868695928595829562865265988296956292717283918386328132)) = box12112_16_gram410_run0 := by decide +kernel

private theorem box12112_16_gram410_run : box12112_16_gram409_left.bind (run row12112Orientation.signs 14 0x92868695928595829562865265988296956292717283918386328132) = box12112_16_gram410_run0 :=
  box12112_16_gram410_run0_eq

def box12112_16_gram410 : Tree 12 := .close 14 0x92868695928595829562865265988296956292717283918386328132
private theorem box12112_16_gram410_checked : box12112_16_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram409_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram410_run (by decide +kernel)

private def box12112_16_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram409_right.bind (run row12112Orientation.signs 6 0x703292717283718351828132))).map Grid.toRows)
private def box12112_16_gram411_run0 : Option (Grid 12) := box12112_16_gram411_run0Rows.map Grid.ofRows
private theorem box12112_16_gram411_run0_eq : (box12112_16_gram409_right.bind (run row12112Orientation.signs 6 0x703292717283718351828132)) = box12112_16_gram411_run0 := by decide +kernel

private theorem box12112_16_gram411_run : box12112_16_gram409_right.bind (run row12112Orientation.signs 6 0x703292717283718351828132) = box12112_16_gram411_run0 :=
  box12112_16_gram411_run0_eq

private def box12112_16_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram411_run0 0 0 3 6 (-19846246337345) false).map Grid.toRows)
private def box12112_16_gram411_left : Option (Grid 12) := box12112_16_gram411_leftRows.map Grid.ofRows
private theorem box12112_16_gram411_left_eq : splitChild? row12112Orientation.signs box12112_16_gram411_run0 0 0 3 6 (-19846246337345) false = box12112_16_gram411_left := by decide +kernel

private def box12112_16_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram411_run0 0 0 3 6 (-19846246337345) true).map Grid.toRows)
private def box12112_16_gram411_right : Option (Grid 12) := box12112_16_gram411_rightRows.map Grid.ofRows
private theorem box12112_16_gram411_right_eq : splitChild? row12112Orientation.signs box12112_16_gram411_run0 0 0 3 6 (-19846246337345) true = box12112_16_gram411_right := by decide +kernel

private def box12112_16_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram411_left.bind (run row12112Orientation.signs 32 0x42818461425186418431432164805496429692866194816365829562849143919271869064808063918290829062849190718690928691829062869092868063906286909286906380639362927190718690928690638063918293628690928690638063936292719071869090639182936292719071928680639182906286326130928686738632763265326032))).map Grid.toRows)
private def box12112_16_gram412_run0 : Option (Grid 12) := box12112_16_gram412_run0Rows.map Grid.ofRows
private theorem box12112_16_gram412_run0_eq : (box12112_16_gram411_left.bind (run row12112Orientation.signs 32 0x42818461425186418431432164805496429692866194816365829562849143919271869064808063918290829062849190718690928691829062869092868063906286909286906380639362927190718690928690638063918293628690928690638063936292719071869090639182936292719071928680639182906286326130928686738632763265326032)) = box12112_16_gram412_run0 := by decide +kernel

private def box12112_16_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram412_run0.bind (run row12112Orientation.signs 32 0x428184614251864184314321648054964296928661948163658295628491439192718690648080639182908290628491907186909286918290628690928680639062869092869063806393629271))).map Grid.toRows)
private def box12112_16_gram412_run32 : Option (Grid 12) := box12112_16_gram412_run32Rows.map Grid.ofRows
private theorem box12112_16_gram412_run32_eq : (box12112_16_gram412_run0.bind (run row12112Orientation.signs 32 0x428184614251864184314321648054964296928661948163658295628491439192718690648080639182908290628491907186909286918290628690928680639062869092869063806393629271)) = box12112_16_gram412_run32 := by decide +kernel

private def box12112_16_gram412_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram412_run32.bind (run row12112Orientation.signs 7 0x4281846142518641843143216480))).map Grid.toRows)
private def box12112_16_gram412_run64 : Option (Grid 12) := box12112_16_gram412_run64Rows.map Grid.ofRows
private theorem box12112_16_gram412_run64_eq : (box12112_16_gram412_run32.bind (run row12112Orientation.signs 7 0x4281846142518641843143216480)) = box12112_16_gram412_run64 := by decide +kernel

private theorem box12112_16_gram412_run : box12112_16_gram411_left.bind (run row12112Orientation.signs 71 0x42818461425186418431432164805496429692866194816365829562849143919271869064808063918290829062849190718690928691829062869092868063906286909286906380639362927190718690928690638063918293628690928690638063936292719071869090639182936292719071928680639182906286326130928686738632763265326032) = box12112_16_gram412_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0x42818461425186418431432164805496429692866194816365829562849143919271869064808063918290829062849190718690928691829062869092868063906286909286906380639362927190718690928690638063918293628690928690638063936292719071869090639182936292719071928680639182906286326130928686738632763265326032 box12112_16_gram412_run0_eq (run_from_eq row12112Orientation.signs 32 7 0x428184614251864184314321648054964296928661948163658295628491439192718690648080639182908290628491907186909286918290628690928680639062869092869063806393629271 box12112_16_gram412_run32_eq (box12112_16_gram412_run64_eq))

def box12112_16_gram412 : Tree 12 := .close 71 0x42818461425186418431432164805496429692866194816365829562849143919271869064808063918290829062849190718690928691829062869092868063906286909286906380639362927190718690928690638063918293628690928690638063936292719071869090639182936292719071928680639182906286326130928686738632763265326032
private theorem box12112_16_gram412_checked : box12112_16_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram411_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram412_run (by decide +kernel)

private def box12112_16_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram411_right.bind (run row12112Orientation.signs 4 0x6130867376326032))).map Grid.toRows)
private def box12112_16_gram413_run0 : Option (Grid 12) := box12112_16_gram413_run0Rows.map Grid.ofRows
private theorem box12112_16_gram413_run0_eq : (box12112_16_gram411_right.bind (run row12112Orientation.signs 4 0x6130867376326032)) = box12112_16_gram413_run0 := by decide +kernel

private theorem box12112_16_gram413_run : box12112_16_gram411_right.bind (run row12112Orientation.signs 4 0x6130867376326032) = box12112_16_gram413_run0 :=
  box12112_16_gram413_run0_eq

private def box12112_16_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram413_run0 0 0 2 8 (-79948863757265) false).map Grid.toRows)
private def box12112_16_gram413_left : Option (Grid 12) := box12112_16_gram413_leftRows.map Grid.ofRows
private theorem box12112_16_gram413_left_eq : splitChild? row12112Orientation.signs box12112_16_gram413_run0 0 0 2 8 (-79948863757265) false = box12112_16_gram413_left := by decide +kernel

private def box12112_16_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram413_run0 0 0 2 8 (-79948863757265) true).map Grid.toRows)
private def box12112_16_gram413_right : Option (Grid 12) := box12112_16_gram413_rightRows.map Grid.ofRows
private theorem box12112_16_gram413_right_eq : splitChild? row12112Orientation.signs box12112_16_gram413_run0 0 0 2 8 (-79948863757265) true = box12112_16_gram413_right := by decide +kernel

private def box12112_16_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram413_left.bind (run row12112Orientation.signs 8 0x61946483849143919182928686328132))).map Grid.toRows)
private def box12112_16_gram414_run0 : Option (Grid 12) := box12112_16_gram414_run0Rows.map Grid.ofRows
private theorem box12112_16_gram414_run0_eq : (box12112_16_gram413_left.bind (run row12112Orientation.signs 8 0x61946483849143919182928686328132)) = box12112_16_gram414_run0 := by decide +kernel

private theorem box12112_16_gram414_run : box12112_16_gram413_left.bind (run row12112Orientation.signs 8 0x61946483849143919182928686328132) = box12112_16_gram414_run0 :=
  box12112_16_gram414_run0_eq

def box12112_16_gram414 : Tree 12 := .close 8 0x61946483849143919182928686328132
private theorem box12112_16_gram414_checked : box12112_16_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram413_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram414_run (by decide +kernel)

private def box12112_16_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram413_right.bind (run row12112Orientation.signs 12 0x436264324281843143214310402164804285863281328032))).map Grid.toRows)
private def box12112_16_gram415_run0 : Option (Grid 12) := box12112_16_gram415_run0Rows.map Grid.ofRows
private theorem box12112_16_gram415_run0_eq : (box12112_16_gram413_right.bind (run row12112Orientation.signs 12 0x436264324281843143214310402164804285863281328032)) = box12112_16_gram415_run0 := by decide +kernel

private theorem box12112_16_gram415_run : box12112_16_gram413_right.bind (run row12112Orientation.signs 12 0x436264324281843143214310402164804285863281328032) = box12112_16_gram415_run0 :=
  box12112_16_gram415_run0_eq

def box12112_16_gram415 : Tree 12 := .close 12 0x436264324281843143214310402164804285863281328032
private theorem box12112_16_gram415_checked : box12112_16_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram413_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram415_run (by decide +kernel)

def box12112_16_gram413 : Tree 12 := .split 4 0x6130867376326032 2 8 (-79948863757265) box12112_16_gram414 box12112_16_gram415
private theorem box12112_16_gram413_checked : box12112_16_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram411_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram413_run box12112_16_gram413_left_eq box12112_16_gram413_right_eq box12112_16_gram414_checked box12112_16_gram415_checked

def box12112_16_gram411 : Tree 12 := .split 6 0x703292717283718351828132 3 6 (-19846246337345) box12112_16_gram412 box12112_16_gram413
private theorem box12112_16_gram411_checked : box12112_16_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram409_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram411_run box12112_16_gram411_left_eq box12112_16_gram411_right_eq box12112_16_gram412_checked box12112_16_gram413_checked

def box12112_16_gram409 : Tree 12 := .split 4 0x9362927172636532 2 8 (-91492429629099) box12112_16_gram410 box12112_16_gram411
private theorem box12112_16_gram409_checked : box12112_16_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram408_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram409_run box12112_16_gram409_left_eq box12112_16_gram409_right_eq box12112_16_gram410_checked box12112_16_gram411_checked

private theorem box12112_16_gram416_run : box12112_16_gram408_right.bind (run row12112Orientation.signs 0 0x0) = box12112_16_gram408_right :=
  run_from_zero row12112Orientation.signs 0 box12112_16_gram408_right

private def box12112_16_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram408_right 0 0 2 8 (-91492429629099) false).map Grid.toRows)
private def box12112_16_gram416_left : Option (Grid 12) := box12112_16_gram416_leftRows.map Grid.ofRows
private theorem box12112_16_gram416_left_eq : splitChild? row12112Orientation.signs box12112_16_gram408_right 0 0 2 8 (-91492429629099) false = box12112_16_gram416_left := by decide +kernel

private def box12112_16_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram408_right 0 0 2 8 (-91492429629099) true).map Grid.toRows)
private def box12112_16_gram416_right : Option (Grid 12) := box12112_16_gram416_rightRows.map Grid.ofRows
private theorem box12112_16_gram416_right_eq : splitChild? row12112Orientation.signs box12112_16_gram408_right 0 0 2 8 (-91492429629099) true = box12112_16_gram416_right := by decide +kernel

private def box12112_16_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram416_left.bind (run row12112Orientation.signs 5 0x90219271728386328132))).map Grid.toRows)
private def box12112_16_gram417_run0 : Option (Grid 12) := box12112_16_gram417_run0Rows.map Grid.ofRows
private theorem box12112_16_gram417_run0_eq : (box12112_16_gram416_left.bind (run row12112Orientation.signs 5 0x90219271728386328132)) = box12112_16_gram417_run0 := by decide +kernel

private theorem box12112_16_gram417_run : box12112_16_gram416_left.bind (run row12112Orientation.signs 5 0x90219271728386328132) = box12112_16_gram417_run0 :=
  box12112_16_gram417_run0_eq

private def box12112_16_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram417_run0 0 0 3 6 (4003703168281) false).map Grid.toRows)
private def box12112_16_gram417_left : Option (Grid 12) := box12112_16_gram417_leftRows.map Grid.ofRows
private theorem box12112_16_gram417_left_eq : splitChild? row12112Orientation.signs box12112_16_gram417_run0 0 0 3 6 (4003703168281) false = box12112_16_gram417_left := by decide +kernel

private def box12112_16_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram417_run0 0 0 3 6 (4003703168281) true).map Grid.toRows)
private def box12112_16_gram417_right : Option (Grid 12) := box12112_16_gram417_rightRows.map Grid.ofRows
private theorem box12112_16_gram417_right_eq : splitChild? row12112Orientation.signs box12112_16_gram417_run0 0 0 3 6 (4003703168281) true = box12112_16_gram417_right := by decide +kernel

private def box12112_16_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram417_left.bind (run row12112Orientation.signs 32 0x6310619860988096908691838163806393629071869092869065918390638063958265829562936286909286806390718690706392719071768391838673906370639362863276326532613260326130))).map Grid.toRows)
private def box12112_16_gram418_run0 : Option (Grid 12) := box12112_16_gram418_run0Rows.map Grid.ofRows
private theorem box12112_16_gram418_run0_eq : (box12112_16_gram417_left.bind (run row12112Orientation.signs 32 0x6310619860988096908691838163806393629071869092869065918390638063958265829562936286909286806390718690706392719071768391838673906370639362863276326532613260326130)) = box12112_16_gram418_run0 := by decide +kernel

private def box12112_16_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram418_run0.bind (run row12112Orientation.signs 8 0x63106198609880969086918381638063))).map Grid.toRows)
private def box12112_16_gram418_run32 : Option (Grid 12) := box12112_16_gram418_run32Rows.map Grid.ofRows
private theorem box12112_16_gram418_run32_eq : (box12112_16_gram418_run0.bind (run row12112Orientation.signs 8 0x63106198609880969086918381638063)) = box12112_16_gram418_run32 := by decide +kernel

private theorem box12112_16_gram418_run : box12112_16_gram417_left.bind (run row12112Orientation.signs 40 0x6310619860988096908691838163806393629071869092869065918390638063958265829562936286909286806390718690706392719071768391838673906370639362863276326532613260326130) = box12112_16_gram418_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x6310619860988096908691838163806393629071869092869065918390638063958265829562936286909286806390718690706392719071768391838673906370639362863276326532613260326130 box12112_16_gram418_run0_eq (box12112_16_gram418_run32_eq)

def box12112_16_gram418 : Tree 12 := .close 40 0x6310619860988096908691838163806393629071869092869065918390638063958265829562936286909286806390718690706392719071768391838673906370639362863276326532613260326130
private theorem box12112_16_gram418_checked : box12112_16_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram417_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram418_run (by decide +kernel)

private def box12112_16_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram417_right.bind (run row12112Orientation.signs 16 0x7683869080638690806386909071706376839183867390639362613260326130))).map Grid.toRows)
private def box12112_16_gram419_run0 : Option (Grid 12) := box12112_16_gram419_run0Rows.map Grid.ofRows
private theorem box12112_16_gram419_run0_eq : (box12112_16_gram417_right.bind (run row12112Orientation.signs 16 0x7683869080638690806386909071706376839183867390639362613260326130)) = box12112_16_gram419_run0 := by decide +kernel

private theorem box12112_16_gram419_run : box12112_16_gram417_right.bind (run row12112Orientation.signs 16 0x7683869080638690806386909071706376839183867390639362613260326130) = box12112_16_gram419_run0 :=
  box12112_16_gram419_run0_eq

private def box12112_16_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram419_run0 0 0 2 8 (-103035995500933) false).map Grid.toRows)
private def box12112_16_gram419_left : Option (Grid 12) := box12112_16_gram419_leftRows.map Grid.ofRows
private theorem box12112_16_gram419_left_eq : splitChild? row12112Orientation.signs box12112_16_gram419_run0 0 0 2 8 (-103035995500933) false = box12112_16_gram419_left := by decide +kernel

private def box12112_16_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram419_run0 0 0 2 8 (-103035995500933) true).map Grid.toRows)
private def box12112_16_gram419_right : Option (Grid 12) := box12112_16_gram419_rightRows.map Grid.ofRows
private theorem box12112_16_gram419_right_eq : splitChild? row12112Orientation.signs box12112_16_gram419_run0 0 0 2 8 (-103035995500933) true = box12112_16_gram419_right := by decide +kernel

private def box12112_16_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram419_left.bind (run row12112Orientation.signs 6 0x986286328296928686329271))).map Grid.toRows)
private def box12112_16_gram420_run0 : Option (Grid 12) := box12112_16_gram420_run0Rows.map Grid.ofRows
private theorem box12112_16_gram420_run0_eq : (box12112_16_gram419_left.bind (run row12112Orientation.signs 6 0x986286328296928686329271)) = box12112_16_gram420_run0 := by decide +kernel

private theorem box12112_16_gram420_run : box12112_16_gram419_left.bind (run row12112Orientation.signs 6 0x986286328296928686329271) = box12112_16_gram420_run0 :=
  box12112_16_gram420_run0_eq

def box12112_16_gram420 : Tree 12 := .close 6 0x986286328296928686329271
private theorem box12112_16_gram420_checked : box12112_16_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram419_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram420_run (by decide +kernel)

private def box12112_16_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram419_right.bind (run row12112Orientation.signs 32 0x6194648384914321869091838163936290524391927186909286918390638063958293825082936286909286806392719071903186909183817390638063938293627132927190718690928672839183726390638063938281329271))).map Grid.toRows)
private def box12112_16_gram421_run0 : Option (Grid 12) := box12112_16_gram421_run0Rows.map Grid.ofRows
private theorem box12112_16_gram421_run0_eq : (box12112_16_gram419_right.bind (run row12112Orientation.signs 32 0x6194648384914321869091838163936290524391927186909286918390638063958293825082936286909286806392719071903186909183817390638063938293627132927190718690928672839183726390638063938281329271)) = box12112_16_gram421_run0 := by decide +kernel

private def box12112_16_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram421_run0.bind (run row12112Orientation.signs 14 0x61946483849143218690918381639362905243919271869092869183))).map Grid.toRows)
private def box12112_16_gram421_run32 : Option (Grid 12) := box12112_16_gram421_run32Rows.map Grid.ofRows
private theorem box12112_16_gram421_run32_eq : (box12112_16_gram421_run0.bind (run row12112Orientation.signs 14 0x61946483849143218690918381639362905243919271869092869183)) = box12112_16_gram421_run32 := by decide +kernel

private theorem box12112_16_gram421_run : box12112_16_gram419_right.bind (run row12112Orientation.signs 46 0x6194648384914321869091838163936290524391927186909286918390638063958293825082936286909286806392719071903186909183817390638063938293627132927190718690928672839183726390638063938281329271) = box12112_16_gram421_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x6194648384914321869091838163936290524391927186909286918390638063958293825082936286909286806392719071903186909183817390638063938293627132927190718690928672839183726390638063938281329271 box12112_16_gram421_run0_eq (box12112_16_gram421_run32_eq)

def box12112_16_gram421 : Tree 12 := .close 46 0x6194648384914321869091838163936290524391927186909286918390638063958293825082936286909286806392719071903186909183817390638063938293627132927190718690928672839183726390638063938281329271
private theorem box12112_16_gram421_checked : box12112_16_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram419_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram421_run (by decide +kernel)

def box12112_16_gram419 : Tree 12 := .split 16 0x7683869080638690806386909071706376839183867390639362613260326130 2 8 (-103035995500933) box12112_16_gram420 box12112_16_gram421
private theorem box12112_16_gram419_checked : box12112_16_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram417_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram419_run box12112_16_gram419_left_eq box12112_16_gram419_right_eq box12112_16_gram420_checked box12112_16_gram421_checked

def box12112_16_gram417 : Tree 12 := .split 5 0x90219271728386328132 3 6 (4003703168281) box12112_16_gram418 box12112_16_gram419
private theorem box12112_16_gram417_checked : box12112_16_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram416_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram417_run box12112_16_gram417_left_eq box12112_16_gram417_right_eq box12112_16_gram418_checked box12112_16_gram419_checked

private def box12112_16_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram416_right.bind (run row12112Orientation.signs 6 0x867376327283728190218132))).map Grid.toRows)
private def box12112_16_gram422_run0 : Option (Grid 12) := box12112_16_gram422_run0Rows.map Grid.ofRows
private theorem box12112_16_gram422_run0_eq : (box12112_16_gram416_right.bind (run row12112Orientation.signs 6 0x867376327283728190218132)) = box12112_16_gram422_run0 := by decide +kernel

private theorem box12112_16_gram422_run : box12112_16_gram416_right.bind (run row12112Orientation.signs 6 0x867376327283728190218132) = box12112_16_gram422_run0 :=
  box12112_16_gram422_run0_eq

private def box12112_16_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram422_run0 0 0 3 6 (4003703168281) false).map Grid.toRows)
private def box12112_16_gram422_left : Option (Grid 12) := box12112_16_gram422_leftRows.map Grid.ofRows
private theorem box12112_16_gram422_left_eq : splitChild? row12112Orientation.signs box12112_16_gram422_run0 0 0 3 6 (4003703168281) false = box12112_16_gram422_left := by decide +kernel

private def box12112_16_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram422_run0 0 0 3 6 (4003703168281) true).map Grid.toRows)
private def box12112_16_gram422_right : Option (Grid 12) := box12112_16_gram422_rightRows.map Grid.ofRows
private theorem box12112_16_gram422_right_eq : splitChild? row12112Orientation.signs box12112_16_gram422_run0 0 0 3 6 (4003703168281) true = box12112_16_gram422_right := by decide +kernel

private def box12112_16_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram422_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b2767683b1628632613260326130))).map Grid.toRows)
private def box12112_16_gram423_run0 : Option (Grid 12) := box12112_16_gram423_run0Rows.map Grid.ofRows
private theorem box12112_16_gram423_run0_eq : (box12112_16_gram422_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b2767683b1628632613260326130)) = box12112_16_gram423_run0 := by decide +kernel

private theorem box12112_16_gram423_run : box12112_16_gram422_left.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b2767683b1628632613260326130) = box12112_16_gram423_run0 :=
  box12112_16_gram423_run0_eq

private def box12112_16_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram423_run0 0 0 2 8 (-79948863757265) false).map Grid.toRows)
private def box12112_16_gram423_left : Option (Grid 12) := box12112_16_gram423_leftRows.map Grid.ofRows
private theorem box12112_16_gram423_left_eq : splitChild? row12112Orientation.signs box12112_16_gram423_run0 0 0 2 8 (-79948863757265) false = box12112_16_gram423_left := by decide +kernel

private def box12112_16_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram423_run0 0 0 2 8 (-79948863757265) true).map Grid.toRows)
private def box12112_16_gram423_right : Option (Grid 12) := box12112_16_gram423_rightRows.map Grid.ofRows
private theorem box12112_16_gram423_right_eq : splitChild? row12112Orientation.signs box12112_16_gram423_run0 0 0 2 8 (-79948863757265) true = box12112_16_gram423_right := by decide +kernel

private def box12112_16_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram423_left.bind (run row12112Orientation.signs 32 0x81528132825151baa1b6b1a56194a6b3b5a3b563a6536582b372b172a32186906480a3b7b263b372a35284919071a251a194b26390639182b372936270329271928672837183b263806353825182b37286328132))).map Grid.toRows)
private def box12112_16_gram424_run0 : Option (Grid 12) := box12112_16_gram424_run0Rows.map Grid.ofRows
private theorem box12112_16_gram424_run0_eq : (box12112_16_gram423_left.bind (run row12112Orientation.signs 32 0x81528132825151baa1b6b1a56194a6b3b5a3b563a6536582b372b172a32186906480a3b7b263b372a35284919071a251a194b26390639182b372936270329271928672837183b263806353825182b37286328132)) = box12112_16_gram424_run0 := by decide +kernel

private def box12112_16_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram424_run0.bind (run row12112Orientation.signs 10 0x81528132825151baa1b6b1a56194a6b3b5a3b563))).map Grid.toRows)
private def box12112_16_gram424_run32 : Option (Grid 12) := box12112_16_gram424_run32Rows.map Grid.ofRows
private theorem box12112_16_gram424_run32_eq : (box12112_16_gram424_run0.bind (run row12112Orientation.signs 10 0x81528132825151baa1b6b1a56194a6b3b5a3b563)) = box12112_16_gram424_run32 := by decide +kernel

private theorem box12112_16_gram424_run : box12112_16_gram423_left.bind (run row12112Orientation.signs 42 0x81528132825151baa1b6b1a56194a6b3b5a3b563a6536582b372b172a32186906480a3b7b263b372a35284919071a251a194b26390639182b372936270329271928672837183b263806353825182b37286328132) = box12112_16_gram424_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x81528132825151baa1b6b1a56194a6b3b5a3b563a6536582b372b172a32186906480a3b7b263b372a35284919071a251a194b26390639182b372936270329271928672837183b263806353825182b37286328132 box12112_16_gram424_run0_eq (box12112_16_gram424_run32_eq)

def box12112_16_gram424 : Tree 12 := .close 42 0x81528132825151baa1b6b1a56194a6b3b5a3b563a6536582b372b172a32186906480a3b7b263b372a35284919071a251a194b26390639182b372936270329271928672837183b263806353825182b37286328132
private theorem box12112_16_gram424_checked : box12112_16_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram423_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram424_run (by decide +kernel)

private def box12112_16_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram423_right.bind (run row12112Orientation.signs 26 0xb142b432b1324281843143214310b387b1a5a194b873b863b563b26391824021b38792864285b863658253825182b37286328132))).map Grid.toRows)
private def box12112_16_gram425_run0 : Option (Grid 12) := box12112_16_gram425_run0Rows.map Grid.ofRows
private theorem box12112_16_gram425_run0_eq : (box12112_16_gram423_right.bind (run row12112Orientation.signs 26 0xb142b432b1324281843143214310b387b1a5a194b873b863b563b26391824021b38792864285b863658253825182b37286328132)) = box12112_16_gram425_run0 := by decide +kernel

private theorem box12112_16_gram425_run : box12112_16_gram423_right.bind (run row12112Orientation.signs 26 0xb142b432b1324281843143214310b387b1a5a194b873b863b563b26391824021b38792864285b863658253825182b37286328132) = box12112_16_gram425_run0 :=
  box12112_16_gram425_run0_eq

def box12112_16_gram425 : Tree 12 := .close 26 0xb142b432b1324281843143214310b387b1a5a194b873b863b563b26391824021b38792864285b863658253825182b37286328132
private theorem box12112_16_gram425_checked : box12112_16_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram423_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram425_run (by decide +kernel)

def box12112_16_gram423 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b2767683b1628632613260326130 2 8 (-79948863757265) box12112_16_gram424 box12112_16_gram425
private theorem box12112_16_gram423_checked : box12112_16_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram422_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram423_run box12112_16_gram423_left_eq box12112_16_gram423_right_eq box12112_16_gram424_checked box12112_16_gram425_checked

private def box12112_16_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram422_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b1626130))).map Grid.toRows)
private def box12112_16_gram426_run0 : Option (Grid 12) := box12112_16_gram426_run0Rows.map Grid.ofRows
private theorem box12112_16_gram426_run0_eq : (box12112_16_gram422_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b1626130)) = box12112_16_gram426_run0 := by decide +kernel

private theorem box12112_16_gram426_run : box12112_16_gram422_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b263b1626130) = box12112_16_gram426_run0 :=
  box12112_16_gram426_run0_eq

private def box12112_16_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram426_run0 0 0 2 8 (-79948863757265) false).map Grid.toRows)
private def box12112_16_gram426_left : Option (Grid 12) := box12112_16_gram426_leftRows.map Grid.ofRows
private theorem box12112_16_gram426_left_eq : splitChild? row12112Orientation.signs box12112_16_gram426_run0 0 0 2 8 (-79948863757265) false = box12112_16_gram426_left := by decide +kernel

private def box12112_16_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_16_gram426_run0 0 0 2 8 (-79948863757265) true).map Grid.toRows)
private def box12112_16_gram426_right : Option (Grid 12) := box12112_16_gram426_rightRows.map Grid.ofRows
private theorem box12112_16_gram426_right_eq : splitChild? row12112Orientation.signs box12112_16_gram426_run0 0 0 2 8 (-79948863757265) true = box12112_16_gram426_right := by decide +kernel

private def box12112_16_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram426_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183815251bab563a182b372b172a251a8b5b1a5a285b873b863b563b263b372a8b5a194b873b863b563b2639182b3729362927172837183b263658253825182b37286328132))).map Grid.toRows)
private def box12112_16_gram427_run0 : Option (Grid 12) := box12112_16_gram427_run0Rows.map Grid.ofRows
private theorem box12112_16_gram427_run0_eq : (box12112_16_gram426_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183815251bab563a182b372b172a251a8b5b1a5a285b873b863b563b263b372a8b5a194b873b863b563b2639182b3729362927172837183b263658253825182b37286328132)) = box12112_16_gram427_run0 := by decide +kernel

private def box12112_16_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram427_run0.bind (run row12112Orientation.signs 6 0x21b7b1a5a1949183815251ba))).map Grid.toRows)
private def box12112_16_gram427_run32 : Option (Grid 12) := box12112_16_gram427_run32Rows.map Grid.ofRows
private theorem box12112_16_gram427_run32_eq : (box12112_16_gram427_run0.bind (run row12112Orientation.signs 6 0x21b7b1a5a1949183815251ba)) = box12112_16_gram427_run32 := by decide +kernel

private theorem box12112_16_gram427_run : box12112_16_gram426_left.bind (run row12112Orientation.signs 38 0x21b7b1a5a1949183815251bab563a182b372b172a251a8b5b1a5a285b873b863b563b263b372a8b5a194b873b863b563b2639182b3729362927172837183b263658253825182b37286328132) = box12112_16_gram427_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x21b7b1a5a1949183815251bab563a182b372b172a251a8b5b1a5a285b873b863b563b263b372a8b5a194b873b863b563b2639182b3729362927172837183b263658253825182b37286328132 box12112_16_gram427_run0_eq (box12112_16_gram427_run32_eq)

def box12112_16_gram427 : Tree 12 := .close 38 0x21b7b1a5a1949183815251bab563a182b372b172a251a8b5b1a5a285b873b863b563b263b372a8b5a194b873b863b563b2639182b3729362927172837183b263658253825182b37286328132
private theorem box12112_16_gram427_checked : box12112_16_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram426_left = true :=
  Tree.checkToFrom_close_eq box12112_16_gram427_run (by decide +kernel)

private def box12112_16_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram426_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b5639182b38792867183b873b86365825382518286328132))).map Grid.toRows)
private def box12112_16_gram428_run0 : Option (Grid 12) := box12112_16_gram428_run0Rows.map Grid.ofRows
private theorem box12112_16_gram428_run0_eq : (box12112_16_gram426_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b5639182b38792867183b873b86365825382518286328132)) = box12112_16_gram428_run0 := by decide +kernel

private theorem box12112_16_gram428_run : box12112_16_gram426_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b5639182b38792867183b873b86365825382518286328132) = box12112_16_gram428_run0 :=
  box12112_16_gram428_run0_eq

def box12112_16_gram428 : Tree 12 := .close 15 0x21b7b1a5a194b5639182b38792867183b873b86365825382518286328132
private theorem box12112_16_gram428_checked : box12112_16_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram426_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram428_run (by decide +kernel)

def box12112_16_gram426 : Tree 12 := .split 9 0xb263b372b263b372b263b372b263b1626130 2 8 (-79948863757265) box12112_16_gram427 box12112_16_gram428
private theorem box12112_16_gram426_checked : box12112_16_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram422_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram426_run box12112_16_gram426_left_eq box12112_16_gram426_right_eq box12112_16_gram427_checked box12112_16_gram428_checked

def box12112_16_gram422 : Tree 12 := .split 6 0x867376327283728190218132 3 6 (4003703168281) box12112_16_gram423 box12112_16_gram426
private theorem box12112_16_gram422_checked : box12112_16_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram416_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram422_run box12112_16_gram422_left_eq box12112_16_gram422_right_eq box12112_16_gram423_checked box12112_16_gram426_checked

def box12112_16_gram416 : Tree 12 := .split 0 0x0 2 8 (-91492429629099) box12112_16_gram417 box12112_16_gram422
private theorem box12112_16_gram416_checked : box12112_16_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram408_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram416_run box12112_16_gram416_left_eq box12112_16_gram416_right_eq box12112_16_gram417_checked box12112_16_gram422_checked

def box12112_16_gram408 : Tree 12 := .split 1 0x7283 3 6 (-7921271584532) box12112_16_gram409 box12112_16_gram416
private theorem box12112_16_gram408_checked : box12112_16_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram407_left = true :=
  Tree.checkToFrom_split_eq box12112_16_gram408_run box12112_16_gram408_left_eq box12112_16_gram408_right_eq box12112_16_gram409_checked box12112_16_gram416_checked

private def box12112_16_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_16_gram407_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132))).map Grid.toRows)
private def box12112_16_gram429_run0 : Option (Grid 12) := box12112_16_gram429_run0Rows.map Grid.ofRows
private theorem box12112_16_gram429_run0_eq : (box12112_16_gram407_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132)) = box12112_16_gram429_run0 := by decide +kernel

private theorem box12112_16_gram429_run : box12112_16_gram407_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132) = box12112_16_gram429_run0 :=
  box12112_16_gram429_run0_eq

def box12112_16_gram429 : Tree 12 := .close 11 0x43204398428593629271842192864285728386528132
private theorem box12112_16_gram429_checked : box12112_16_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram407_right = true :=
  Tree.checkToFrom_close_eq box12112_16_gram429_run (by decide +kernel)

def box12112_16_gram407 : Tree 12 := .split 6 0x513250325120506365326032 2 8 (-68405297885430) box12112_16_gram408 box12112_16_gram429
private theorem box12112_16_gram407_checked : box12112_16_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram399_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram407_run box12112_16_gram407_left_eq box12112_16_gram407_right_eq box12112_16_gram408_checked box12112_16_gram429_checked

def box12112_16_gram399 : Tree 12 := .split 15 0x321021304210321021303210213032102130321021303210425372302130 3 6 (-31771221090158) box12112_16_gram400 box12112_16_gram407
theorem box12112_16_gram399_checked : box12112_16_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_16_gram275_right = true :=
  Tree.checkToFrom_split_eq box12112_16_gram399_run box12112_16_gram399_left_eq box12112_16_gram399_right_eq box12112_16_gram400_checked box12112_16_gram407_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
