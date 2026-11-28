module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram263_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213032102130321072302130))).map Grid.toRows)
private def box12112_15_gram383_run0 : Option (Grid 12) := box12112_15_gram383_run0Rows.map Grid.ofRows
private theorem box12112_15_gram383_run0_eq : (box12112_15_gram263_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213032102130321072302130)) = box12112_15_gram383_run0 := by decide +kernel

private theorem box12112_15_gram383_run : box12112_15_gram263_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213032102130321072302130) = box12112_15_gram383_run0 :=
  box12112_15_gram383_run0_eq

private def box12112_15_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram383_run0 0 0 3 6 (-32240071005564) false).map Grid.toRows)
private def box12112_15_gram383_left : Option (Grid 12) := box12112_15_gram383_leftRows.map Grid.ofRows
private theorem box12112_15_gram383_left_eq : splitChild? row12112Orientation.signs box12112_15_gram383_run0 0 0 3 6 (-32240071005564) false = box12112_15_gram383_left := by decide +kernel

private def box12112_15_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram383_run0 0 0 3 6 (-32240071005564) true).map Grid.toRows)
private def box12112_15_gram383_right : Option (Grid 12) := box12112_15_gram383_rightRows.map Grid.ofRows
private theorem box12112_15_gram383_right_eq : splitChild? row12112Orientation.signs box12112_15_gram383_run0 0 0 3 6 (-32240071005564) true = box12112_15_gram383_right := by decide +kernel

private theorem box12112_15_gram384_run : box12112_15_gram383_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram383_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram383_left

private def box12112_15_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram383_left 0 0 2 8 (-67952274218334) false).map Grid.toRows)
private def box12112_15_gram384_left : Option (Grid 12) := box12112_15_gram384_leftRows.map Grid.ofRows
private theorem box12112_15_gram384_left_eq : splitChild? row12112Orientation.signs box12112_15_gram383_left 0 0 2 8 (-67952274218334) false = box12112_15_gram384_left := by decide +kernel

private def box12112_15_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram383_left 0 0 2 8 (-67952274218334) true).map Grid.toRows)
private def box12112_15_gram384_right : Option (Grid 12) := box12112_15_gram384_rightRows.map Grid.ofRows
private theorem box12112_15_gram384_right_eq : splitChild? row12112Orientation.signs box12112_15_gram383_left 0 0 2 8 (-67952274218334) true = box12112_15_gram384_right := by decide +kernel

private def box12112_15_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram384_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_15_gram385_run0 : Option (Grid 12) := box12112_15_gram385_run0Rows.map Grid.ofRows
private theorem box12112_15_gram385_run0_eq : (box12112_15_gram384_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_15_gram385_run0 := by decide +kernel

private theorem box12112_15_gram385_run : box12112_15_gram384_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_15_gram385_run0 :=
  box12112_15_gram385_run0_eq

private def box12112_15_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram385_run0 0 0 3 6 (-56118469513563) false).map Grid.toRows)
private def box12112_15_gram385_left : Option (Grid 12) := box12112_15_gram385_leftRows.map Grid.ofRows
private theorem box12112_15_gram385_left_eq : splitChild? row12112Orientation.signs box12112_15_gram385_run0 0 0 3 6 (-56118469513563) false = box12112_15_gram385_left := by decide +kernel

private def box12112_15_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram385_run0 0 0 3 6 (-56118469513563) true).map Grid.toRows)
private def box12112_15_gram385_right : Option (Grid 12) := box12112_15_gram385_rightRows.map Grid.ofRows
private theorem box12112_15_gram385_right_eq : splitChild? row12112Orientation.signs box12112_15_gram385_run0 0 0 3 6 (-56118469513563) true = box12112_15_gram385_right := by decide +kernel

private def box12112_15_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram385_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_15_gram386_run0 : Option (Grid 12) := box12112_15_gram386_run0Rows.map Grid.ofRows
private theorem box12112_15_gram386_run0_eq : (box12112_15_gram385_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_15_gram386_run0 := by decide +kernel

private theorem box12112_15_gram386_run : box12112_15_gram385_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_15_gram386_run0 :=
  box12112_15_gram386_run0_eq

def box12112_15_gram386 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_15_gram386_checked : box12112_15_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram385_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram386_run (by decide +kernel)

private def box12112_15_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram385_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_15_gram387_run0 : Option (Grid 12) := box12112_15_gram387_run0Rows.map Grid.ofRows
private theorem box12112_15_gram387_run0_eq : (box12112_15_gram385_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_15_gram387_run0 := by decide +kernel

private theorem box12112_15_gram387_run : box12112_15_gram385_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_15_gram387_run0 :=
  box12112_15_gram387_run0_eq

private def box12112_15_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram387_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram387_left : Option (Grid 12) := box12112_15_gram387_leftRows.map Grid.ofRows
private theorem box12112_15_gram387_left_eq : splitChild? row12112Orientation.signs box12112_15_gram387_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram387_left := by decide +kernel

private def box12112_15_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram387_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram387_right : Option (Grid 12) := box12112_15_gram387_rightRows.map Grid.ofRows
private theorem box12112_15_gram387_right_eq : splitChild? row12112Orientation.signs box12112_15_gram387_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram387_right := by decide +kernel

private def box12112_15_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram387_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_15_gram388_run0 : Option (Grid 12) := box12112_15_gram388_run0Rows.map Grid.ofRows
private theorem box12112_15_gram388_run0_eq : (box12112_15_gram387_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_15_gram388_run0 := by decide +kernel

private theorem box12112_15_gram388_run : box12112_15_gram387_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_15_gram388_run0 :=
  box12112_15_gram388_run0_eq

def box12112_15_gram388 : Tree 12 := .close 2 0x82968632
private theorem box12112_15_gram388_checked : box12112_15_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram387_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram388_run (by decide +kernel)

private def box12112_15_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram387_right.bind (run row12112Orientation.signs 11 0x92719071918292868673703290217283718381328032))).map Grid.toRows)
private def box12112_15_gram389_run0 : Option (Grid 12) := box12112_15_gram389_run0Rows.map Grid.ofRows
private theorem box12112_15_gram389_run0_eq : (box12112_15_gram387_right.bind (run row12112Orientation.signs 11 0x92719071918292868673703290217283718381328032)) = box12112_15_gram389_run0 := by decide +kernel

private theorem box12112_15_gram389_run : box12112_15_gram387_right.bind (run row12112Orientation.signs 11 0x92719071918292868673703290217283718381328032) = box12112_15_gram389_run0 :=
  box12112_15_gram389_run0_eq

private def box12112_15_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram389_run0 0 0 3 6 (-44179270259564) false).map Grid.toRows)
private def box12112_15_gram389_left : Option (Grid 12) := box12112_15_gram389_leftRows.map Grid.ofRows
private theorem box12112_15_gram389_left_eq : splitChild? row12112Orientation.signs box12112_15_gram389_run0 0 0 3 6 (-44179270259564) false = box12112_15_gram389_left := by decide +kernel

private def box12112_15_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram389_run0 0 0 3 6 (-44179270259564) true).map Grid.toRows)
private def box12112_15_gram389_right : Option (Grid 12) := box12112_15_gram389_rightRows.map Grid.ofRows
private theorem box12112_15_gram389_right_eq : splitChild? row12112Orientation.signs box12112_15_gram389_run0 0 0 3 6 (-44179270259564) true = box12112_15_gram389_right := by decide +kernel

private def box12112_15_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram389_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_15_gram390_run0 : Option (Grid 12) := box12112_15_gram390_run0Rows.map Grid.ofRows
private theorem box12112_15_gram390_run0_eq : (box12112_15_gram389_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_15_gram390_run0 := by decide +kernel

private theorem box12112_15_gram390_run : box12112_15_gram389_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_15_gram390_run0 :=
  box12112_15_gram390_run0_eq

def box12112_15_gram390 : Tree 12 := .close 2 0x82968632
private theorem box12112_15_gram390_checked : box12112_15_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram389_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram390_run (by decide +kernel)

private def box12112_15_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram389_right.bind (run row12112Orientation.signs 26 0x64838491439143818461869061989086869291829082906286328132829692868632869061308296928686739362906276326032))).map Grid.toRows)
private def box12112_15_gram391_run0 : Option (Grid 12) := box12112_15_gram391_run0Rows.map Grid.ofRows
private theorem box12112_15_gram391_run0_eq : (box12112_15_gram389_right.bind (run row12112Orientation.signs 26 0x64838491439143818461869061989086869291829082906286328132829692868632869061308296928686739362906276326032)) = box12112_15_gram391_run0 := by decide +kernel

private theorem box12112_15_gram391_run : box12112_15_gram389_right.bind (run row12112Orientation.signs 26 0x64838491439143818461869061989086869291829082906286328132829692868632869061308296928686739362906276326032) = box12112_15_gram391_run0 :=
  box12112_15_gram391_run0_eq

def box12112_15_gram391 : Tree 12 := .close 26 0x64838491439143818461869061989086869291829082906286328132829692868632869061308296928686739362906276326032
private theorem box12112_15_gram391_checked : box12112_15_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram389_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram391_run (by decide +kernel)

def box12112_15_gram389 : Tree 12 := .split 11 0x92719071918292868673703290217283718381328032 3 6 (-44179270259564) box12112_15_gram390 box12112_15_gram391
private theorem box12112_15_gram389_checked : box12112_15_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram387_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram389_run box12112_15_gram389_left_eq box12112_15_gram389_right_eq box12112_15_gram390_checked box12112_15_gram391_checked

def box12112_15_gram387 : Tree 12 := .split 1 0x7263 2 8 (-91084123580941) box12112_15_gram388 box12112_15_gram389
private theorem box12112_15_gram387_checked : box12112_15_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram385_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram387_run box12112_15_gram387_left_eq box12112_15_gram387_right_eq box12112_15_gram388_checked box12112_15_gram389_checked

def box12112_15_gram385 : Tree 12 := .split 3 0x927172838632 3 6 (-56118469513563) box12112_15_gram386 box12112_15_gram387
private theorem box12112_15_gram385_checked : box12112_15_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram385_run box12112_15_gram385_left_eq box12112_15_gram385_right_eq box12112_15_gram386_checked box12112_15_gram387_checked

private def box12112_15_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram384_right.bind (run row12112Orientation.signs 9 0x432142304320428543818421402142858132))).map Grid.toRows)
private def box12112_15_gram392_run0 : Option (Grid 12) := box12112_15_gram392_run0Rows.map Grid.ofRows
private theorem box12112_15_gram392_run0_eq : (box12112_15_gram384_right.bind (run row12112Orientation.signs 9 0x432142304320428543818421402142858132)) = box12112_15_gram392_run0 := by decide +kernel

private theorem box12112_15_gram392_run : box12112_15_gram384_right.bind (run row12112Orientation.signs 9 0x432142304320428543818421402142858132) = box12112_15_gram392_run0 :=
  box12112_15_gram392_run0_eq

def box12112_15_gram392 : Tree 12 := .close 9 0x432142304320428543818421402142858132
private theorem box12112_15_gram392_checked : box12112_15_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram384_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram392_run (by decide +kernel)

def box12112_15_gram384 : Tree 12 := .split 0 0x0 2 8 (-67952274218334) box12112_15_gram385 box12112_15_gram392
private theorem box12112_15_gram384_checked : box12112_15_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram383_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram384_run box12112_15_gram384_left_eq box12112_15_gram384_right_eq box12112_15_gram385_checked box12112_15_gram392_checked

private def box12112_15_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram383_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_15_gram393_run0 : Option (Grid 12) := box12112_15_gram393_run0Rows.map Grid.ofRows
private theorem box12112_15_gram393_run0_eq : (box12112_15_gram383_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_15_gram393_run0 := by decide +kernel

private theorem box12112_15_gram393_run : box12112_15_gram383_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_15_gram393_run0 :=
  box12112_15_gram393_run0_eq

private def box12112_15_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram393_run0 0 0 2 8 (-67952274218334) false).map Grid.toRows)
private def box12112_15_gram393_left : Option (Grid 12) := box12112_15_gram393_leftRows.map Grid.ofRows
private theorem box12112_15_gram393_left_eq : splitChild? row12112Orientation.signs box12112_15_gram393_run0 0 0 2 8 (-67952274218334) false = box12112_15_gram393_left := by decide +kernel

private def box12112_15_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram393_run0 0 0 2 8 (-67952274218334) true).map Grid.toRows)
private def box12112_15_gram393_right : Option (Grid 12) := box12112_15_gram393_rightRows.map Grid.ofRows
private theorem box12112_15_gram393_right_eq : splitChild? row12112Orientation.signs box12112_15_gram393_run0 0 0 2 8 (-67952274218334) true = box12112_15_gram393_right := by decide +kernel

private def box12112_15_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram393_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_15_gram394_run0 : Option (Grid 12) := box12112_15_gram394_run0Rows.map Grid.ofRows
private theorem box12112_15_gram394_run0_eq : (box12112_15_gram393_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_15_gram394_run0 := by decide +kernel

private theorem box12112_15_gram394_run : box12112_15_gram393_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_15_gram394_run0 :=
  box12112_15_gram394_run0_eq

private def box12112_15_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram394_run0 0 0 3 6 (-8361672497565) false).map Grid.toRows)
private def box12112_15_gram394_left : Option (Grid 12) := box12112_15_gram394_leftRows.map Grid.ofRows
private theorem box12112_15_gram394_left_eq : splitChild? row12112Orientation.signs box12112_15_gram394_run0 0 0 3 6 (-8361672497565) false = box12112_15_gram394_left := by decide +kernel

private def box12112_15_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram394_run0 0 0 3 6 (-8361672497565) true).map Grid.toRows)
private def box12112_15_gram394_right : Option (Grid 12) := box12112_15_gram394_rightRows.map Grid.ofRows
private theorem box12112_15_gram394_right_eq : splitChild? row12112Orientation.signs box12112_15_gram394_run0 0 0 3 6 (-8361672497565) true = box12112_15_gram394_right := by decide +kernel

private def box12112_15_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram394_left.bind (run row12112Orientation.signs 6 0x918393629271867372636532))).map Grid.toRows)
private def box12112_15_gram395_run0 : Option (Grid 12) := box12112_15_gram395_run0Rows.map Grid.ofRows
private theorem box12112_15_gram395_run0_eq : (box12112_15_gram394_left.bind (run row12112Orientation.signs 6 0x918393629271867372636532)) = box12112_15_gram395_run0 := by decide +kernel

private theorem box12112_15_gram395_run : box12112_15_gram394_left.bind (run row12112Orientation.signs 6 0x918393629271867372636532) = box12112_15_gram395_run0 :=
  box12112_15_gram395_run0_eq

private def box12112_15_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram395_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram395_left : Option (Grid 12) := box12112_15_gram395_leftRows.map Grid.ofRows
private theorem box12112_15_gram395_left_eq : splitChild? row12112Orientation.signs box12112_15_gram395_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram395_left := by decide +kernel

private def box12112_15_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram395_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram395_right : Option (Grid 12) := box12112_15_gram395_rightRows.map Grid.ofRows
private theorem box12112_15_gram395_right_eq : splitChild? row12112Orientation.signs box12112_15_gram395_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram395_right := by decide +kernel

private def box12112_15_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram395_left.bind (run row12112Orientation.signs 13 0x9286928595829562865265988296956292717283918386328132))).map Grid.toRows)
private def box12112_15_gram396_run0 : Option (Grid 12) := box12112_15_gram396_run0Rows.map Grid.ofRows
private theorem box12112_15_gram396_run0_eq : (box12112_15_gram395_left.bind (run row12112Orientation.signs 13 0x9286928595829562865265988296956292717283918386328132)) = box12112_15_gram396_run0 := by decide +kernel

private theorem box12112_15_gram396_run : box12112_15_gram395_left.bind (run row12112Orientation.signs 13 0x9286928595829562865265988296956292717283918386328132) = box12112_15_gram396_run0 :=
  box12112_15_gram396_run0_eq

def box12112_15_gram396 : Tree 12 := .close 13 0x9286928595829562865265988296956292717283918386328132
private theorem box12112_15_gram396_checked : box12112_15_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram395_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram396_run (by decide +kernel)

private def box12112_15_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram395_right.bind (run row12112Orientation.signs 10 0x9071867376327032927190217283718391828132))).map Grid.toRows)
private def box12112_15_gram397_run0 : Option (Grid 12) := box12112_15_gram397_run0Rows.map Grid.ofRows
private theorem box12112_15_gram397_run0_eq : (box12112_15_gram395_right.bind (run row12112Orientation.signs 10 0x9071867376327032927190217283718391828132)) = box12112_15_gram397_run0 := by decide +kernel

private theorem box12112_15_gram397_run : box12112_15_gram395_right.bind (run row12112Orientation.signs 10 0x9071867376327032927190217283718391828132) = box12112_15_gram397_run0 :=
  box12112_15_gram397_run0_eq

private def box12112_15_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram397_run0 0 0 3 6 (-20300871751565) false).map Grid.toRows)
private def box12112_15_gram397_left : Option (Grid 12) := box12112_15_gram397_leftRows.map Grid.ofRows
private theorem box12112_15_gram397_left_eq : splitChild? row12112Orientation.signs box12112_15_gram397_run0 0 0 3 6 (-20300871751565) false = box12112_15_gram397_left := by decide +kernel

private def box12112_15_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram397_run0 0 0 3 6 (-20300871751565) true).map Grid.toRows)
private def box12112_15_gram397_right : Option (Grid 12) := box12112_15_gram397_rightRows.map Grid.ofRows
private theorem box12112_15_gram397_right_eq : splitChild? row12112Orientation.signs box12112_15_gram397_run0 0 0 3 6 (-20300871751565) true = box12112_15_gram397_right := by decide +kernel

private def box12112_15_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram397_left.bind (run row12112Orientation.signs 32 0x6321619464808063849186909182928690628690928690638063936292718690928690638063918293628690928690638063936292719071869090639182936292868063863260326130))).map Grid.toRows)
private def box12112_15_gram398_run0 : Option (Grid 12) := box12112_15_gram398_run0Rows.map Grid.ofRows
private theorem box12112_15_gram398_run0_eq : (box12112_15_gram397_left.bind (run row12112Orientation.signs 32 0x6321619464808063849186909182928690628690928690638063936292718690928690638063918293628690928690638063936292719071869090639182936292868063863260326130)) = box12112_15_gram398_run0 := by decide +kernel

private def box12112_15_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram398_run0.bind (run row12112Orientation.signs 5 0x63216194648080638491))).map Grid.toRows)
private def box12112_15_gram398_run32 : Option (Grid 12) := box12112_15_gram398_run32Rows.map Grid.ofRows
private theorem box12112_15_gram398_run32_eq : (box12112_15_gram398_run0.bind (run row12112Orientation.signs 5 0x63216194648080638491)) = box12112_15_gram398_run32 := by decide +kernel

private theorem box12112_15_gram398_run : box12112_15_gram397_left.bind (run row12112Orientation.signs 37 0x6321619464808063849186909182928690628690928690638063936292718690928690638063918293628690928690638063936292719071869090639182936292868063863260326130) = box12112_15_gram398_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x6321619464808063849186909182928690628690928690638063936292718690928690638063918293628690928690638063936292719071869090639182936292868063863260326130 box12112_15_gram398_run0_eq (box12112_15_gram398_run32_eq)

def box12112_15_gram398 : Tree 12 := .close 37 0x6321619464808063849186909182928690628690928690638063936292718690928690638063918293628690928690638063936292719071869090639182936292868063863260326130
private theorem box12112_15_gram398_checked : box12112_15_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram397_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram398_run (by decide +kernel)

private def box12112_15_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram397_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632b16586736130))).map Grid.toRows)
private def box12112_15_gram399_run0 : Option (Grid 12) := box12112_15_gram399_run0Rows.map Grid.ofRows
private theorem box12112_15_gram399_run0_eq : (box12112_15_gram397_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632b16586736130)) = box12112_15_gram399_run0 := by decide +kernel

private theorem box12112_15_gram399_run : box12112_15_gram397_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632b16586736130) = box12112_15_gram399_run0 :=
  box12112_15_gram399_run0_eq

private def box12112_15_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram399_run0 0 0 2 8 (-79518198899638) false).map Grid.toRows)
private def box12112_15_gram399_left : Option (Grid 12) := box12112_15_gram399_leftRows.map Grid.ofRows
private theorem box12112_15_gram399_left_eq : splitChild? row12112Orientation.signs box12112_15_gram399_run0 0 0 2 8 (-79518198899638) false = box12112_15_gram399_left := by decide +kernel

private def box12112_15_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram399_run0 0 0 2 8 (-79518198899638) true).map Grid.toRows)
private def box12112_15_gram399_right : Option (Grid 12) := box12112_15_gram399_rightRows.map Grid.ofRows
private theorem box12112_15_gram399_right_eq : splitChild? row12112Orientation.signs box12112_15_gram399_run0 0 0 2 8 (-79518198899638) true = box12112_15_gram399_right := by decide +kernel

private def box12112_15_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram399_left.bind (run row12112Orientation.signs 12 0x619464838491439186909182908290629286863281328032))).map Grid.toRows)
private def box12112_15_gram400_run0 : Option (Grid 12) := box12112_15_gram400_run0Rows.map Grid.ofRows
private theorem box12112_15_gram400_run0_eq : (box12112_15_gram399_left.bind (run row12112Orientation.signs 12 0x619464838491439186909182908290629286863281328032)) = box12112_15_gram400_run0 := by decide +kernel

private theorem box12112_15_gram400_run : box12112_15_gram399_left.bind (run row12112Orientation.signs 12 0x619464838491439186909182908290629286863281328032) = box12112_15_gram400_run0 :=
  box12112_15_gram400_run0_eq

def box12112_15_gram400 : Tree 12 := .close 12 0x619464838491439186909182908290629286863281328032
private theorem box12112_15_gram400_checked : box12112_15_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram399_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram400_run (by decide +kernel)

private def box12112_15_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram399_right.bind (run row12112Orientation.signs 32 0xb142b4324281843143214310b387b1a5a194b873b863b563b263a9829182b372b172a251425140215496928642857283b2639582658253825182b37286328132))).map Grid.toRows)
private def box12112_15_gram401_run0 : Option (Grid 12) := box12112_15_gram401_run0Rows.map Grid.ofRows
private theorem box12112_15_gram401_run0_eq : (box12112_15_gram399_right.bind (run row12112Orientation.signs 32 0xb142b4324281843143214310b387b1a5a194b873b863b563b263a9829182b372b172a251425140215496928642857283b2639582658253825182b37286328132)) = box12112_15_gram401_run0 := by decide +kernel

private theorem box12112_15_gram401_run : box12112_15_gram399_right.bind (run row12112Orientation.signs 32 0xb142b4324281843143214310b387b1a5a194b873b863b563b263a9829182b372b172a251425140215496928642857283b2639582658253825182b37286328132) = box12112_15_gram401_run0 :=
  box12112_15_gram401_run0_eq

def box12112_15_gram401 : Tree 12 := .close 32 0xb142b4324281843143214310b387b1a5a194b873b863b563b263a9829182b372b172a251425140215496928642857283b2639582658253825182b37286328132
private theorem box12112_15_gram401_checked : box12112_15_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram399_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram401_run (by decide +kernel)

def box12112_15_gram399 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37676838632b16586736130 2 8 (-79518198899638) box12112_15_gram400 box12112_15_gram401
private theorem box12112_15_gram399_checked : box12112_15_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram397_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram399_run box12112_15_gram399_left_eq box12112_15_gram399_right_eq box12112_15_gram400_checked box12112_15_gram401_checked

def box12112_15_gram397 : Tree 12 := .split 10 0x9071867376327032927190217283718391828132 3 6 (-20300871751565) box12112_15_gram398 box12112_15_gram399
private theorem box12112_15_gram397_checked : box12112_15_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram395_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram397_run box12112_15_gram397_left_eq box12112_15_gram397_right_eq box12112_15_gram398_checked box12112_15_gram399_checked

def box12112_15_gram395 : Tree 12 := .split 6 0x918393629271867372636532 2 8 (-91084123580941) box12112_15_gram396 box12112_15_gram397
private theorem box12112_15_gram395_checked : box12112_15_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram394_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram395_run box12112_15_gram395_left_eq box12112_15_gram395_right_eq box12112_15_gram396_checked box12112_15_gram397_checked

private def box12112_15_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram394_right.bind (run row12112Orientation.signs 2 0xb1626130))).map Grid.toRows)
private def box12112_15_gram402_run0 : Option (Grid 12) := box12112_15_gram402_run0Rows.map Grid.ofRows
private theorem box12112_15_gram402_run0_eq : (box12112_15_gram394_right.bind (run row12112Orientation.signs 2 0xb1626130)) = box12112_15_gram402_run0 := by decide +kernel

private theorem box12112_15_gram402_run : box12112_15_gram394_right.bind (run row12112Orientation.signs 2 0xb1626130) = box12112_15_gram402_run0 :=
  box12112_15_gram402_run0_eq

private def box12112_15_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram402_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram402_left : Option (Grid 12) := box12112_15_gram402_leftRows.map Grid.ofRows
private theorem box12112_15_gram402_left_eq : splitChild? row12112Orientation.signs box12112_15_gram402_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram402_left := by decide +kernel

private def box12112_15_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram402_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram402_right : Option (Grid 12) := box12112_15_gram402_rightRows.map Grid.ofRows
private theorem box12112_15_gram402_right_eq : splitChild? row12112Orientation.signs box12112_15_gram402_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram402_right := by decide +kernel

private def box12112_15_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram402_left.bind (run row12112Orientation.signs 5 0x90219271728386328132))).map Grid.toRows)
private def box12112_15_gram403_run0 : Option (Grid 12) := box12112_15_gram403_run0Rows.map Grid.ofRows
private theorem box12112_15_gram403_run0_eq : (box12112_15_gram402_left.bind (run row12112Orientation.signs 5 0x90219271728386328132)) = box12112_15_gram403_run0 := by decide +kernel

private theorem box12112_15_gram403_run : box12112_15_gram402_left.bind (run row12112Orientation.signs 5 0x90219271728386328132) = box12112_15_gram403_run0 :=
  box12112_15_gram403_run0_eq

private def box12112_15_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram403_run0 0 0 3 6 (3577526756434) false).map Grid.toRows)
private def box12112_15_gram403_left : Option (Grid 12) := box12112_15_gram403_leftRows.map Grid.ofRows
private theorem box12112_15_gram403_left_eq : splitChild? row12112Orientation.signs box12112_15_gram403_run0 0 0 3 6 (3577526756434) false = box12112_15_gram403_left := by decide +kernel

private def box12112_15_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram403_run0 0 0 3 6 (3577526756434) true).map Grid.toRows)
private def box12112_15_gram403_right : Option (Grid 12) := box12112_15_gram403_rightRows.map Grid.ofRows
private theorem box12112_15_gram403_right_eq : splitChild? row12112Orientation.signs box12112_15_gram403_run0 0 0 3 6 (3577526756434) true = box12112_15_gram403_right := by decide +kernel

private def box12112_15_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram403_left.bind (run row12112Orientation.signs 31 0x6320609880969086806390719031869091837183816390638063706393628690928676838063869092719071918386739063706393628632763261326032))).map Grid.toRows)
private def box12112_15_gram404_run0 : Option (Grid 12) := box12112_15_gram404_run0Rows.map Grid.ofRows
private theorem box12112_15_gram404_run0_eq : (box12112_15_gram403_left.bind (run row12112Orientation.signs 31 0x6320609880969086806390719031869091837183816390638063706393628690928676838063869092719071918386739063706393628632763261326032)) = box12112_15_gram404_run0 := by decide +kernel

private theorem box12112_15_gram404_run : box12112_15_gram403_left.bind (run row12112Orientation.signs 31 0x6320609880969086806390719031869091837183816390638063706393628690928676838063869092719071918386739063706393628632763261326032) = box12112_15_gram404_run0 :=
  box12112_15_gram404_run0_eq

def box12112_15_gram404 : Tree 12 := .close 31 0x6320609880969086806390719031869091837183816390638063706393628690928676838063869092719071918386739063706393628632763261326032
private theorem box12112_15_gram404_checked : box12112_15_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram403_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram404_run (by decide +kernel)

private def box12112_15_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram403_right.bind (run row12112Orientation.signs 21 0x726380638690768380638690806386908063869090719063706393629271768391838673936261326032))).map Grid.toRows)
private def box12112_15_gram405_run0 : Option (Grid 12) := box12112_15_gram405_run0Rows.map Grid.ofRows
private theorem box12112_15_gram405_run0_eq : (box12112_15_gram403_right.bind (run row12112Orientation.signs 21 0x726380638690768380638690806386908063869090719063706393629271768391838673936261326032)) = box12112_15_gram405_run0 := by decide +kernel

private theorem box12112_15_gram405_run : box12112_15_gram403_right.bind (run row12112Orientation.signs 21 0x726380638690768380638690806386908063869090719063706393629271768391838673936261326032) = box12112_15_gram405_run0 :=
  box12112_15_gram405_run0_eq

private def box12112_15_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram405_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram405_left : Option (Grid 12) := box12112_15_gram405_leftRows.map Grid.ofRows
private theorem box12112_15_gram405_left_eq : splitChild? row12112Orientation.signs box12112_15_gram405_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram405_left := by decide +kernel

private def box12112_15_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram405_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram405_right : Option (Grid 12) := box12112_15_gram405_rightRows.map Grid.ofRows
private theorem box12112_15_gram405_right_eq : splitChild? row12112Orientation.signs box12112_15_gram405_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram405_right := by decide +kernel

private def box12112_15_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram405_left.bind (run row12112Orientation.signs 5 0x98628632829692868632))).map Grid.toRows)
private def box12112_15_gram406_run0 : Option (Grid 12) := box12112_15_gram406_run0Rows.map Grid.ofRows
private theorem box12112_15_gram406_run0_eq : (box12112_15_gram405_left.bind (run row12112Orientation.signs 5 0x98628632829692868632)) = box12112_15_gram406_run0 := by decide +kernel

private theorem box12112_15_gram406_run : box12112_15_gram405_left.bind (run row12112Orientation.signs 5 0x98628632829692868632) = box12112_15_gram406_run0 :=
  box12112_15_gram406_run0_eq

def box12112_15_gram406 : Tree 12 := .close 5 0x98628632829692868632
private theorem box12112_15_gram406_checked : box12112_15_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram405_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram406_run (by decide +kernel)

private def box12112_15_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram405_right.bind (run row12112Orientation.signs 32 0x619464838491432186909183816380639382908293629052439192719071869092869065918395826582938250829562936292718690928691838063869081739063806393627132907186909286428572839183906380639382813271328690))).map Grid.toRows)
private def box12112_15_gram407_run0 : Option (Grid 12) := box12112_15_gram407_run0Rows.map Grid.ofRows
private theorem box12112_15_gram407_run0_eq : (box12112_15_gram405_right.bind (run row12112Orientation.signs 32 0x619464838491432186909183816380639382908293629052439192719071869092869065918395826582938250829562936292718690928691838063869081739063806393627132907186909286428572839183906380639382813271328690)) = box12112_15_gram407_run0 := by decide +kernel

private def box12112_15_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram407_run0.bind (run row12112Orientation.signs 16 0x6194648384914321869091838163806393829082936290524391927190718690))).map Grid.toRows)
private def box12112_15_gram407_run32 : Option (Grid 12) := box12112_15_gram407_run32Rows.map Grid.ofRows
private theorem box12112_15_gram407_run32_eq : (box12112_15_gram407_run0.bind (run row12112Orientation.signs 16 0x6194648384914321869091838163806393829082936290524391927190718690)) = box12112_15_gram407_run32 := by decide +kernel

private theorem box12112_15_gram407_run : box12112_15_gram405_right.bind (run row12112Orientation.signs 48 0x619464838491432186909183816380639382908293629052439192719071869092869065918395826582938250829562936292718690928691838063869081739063806393627132907186909286428572839183906380639382813271328690) = box12112_15_gram407_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x619464838491432186909183816380639382908293629052439192719071869092869065918395826582938250829562936292718690928691838063869081739063806393627132907186909286428572839183906380639382813271328690 box12112_15_gram407_run0_eq (box12112_15_gram407_run32_eq)

def box12112_15_gram407 : Tree 12 := .close 48 0x619464838491432186909183816380639382908293629052439192719071869092869065918395826582938250829562936292718690928691838063869081739063806393627132907186909286428572839183906380639382813271328690
private theorem box12112_15_gram407_checked : box12112_15_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram405_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram407_run (by decide +kernel)

def box12112_15_gram405 : Tree 12 := .split 21 0x726380638690768380638690806386908063869090719063706393629271768391838673936261326032 2 8 (-102650048262245) box12112_15_gram406 box12112_15_gram407
private theorem box12112_15_gram405_checked : box12112_15_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram403_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram405_run box12112_15_gram405_left_eq box12112_15_gram405_right_eq box12112_15_gram406_checked box12112_15_gram407_checked

def box12112_15_gram403 : Tree 12 := .split 5 0x90219271728386328132 3 6 (3577526756434) box12112_15_gram404 box12112_15_gram405
private theorem box12112_15_gram403_checked : box12112_15_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram402_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram403_run box12112_15_gram403_left_eq box12112_15_gram403_right_eq box12112_15_gram404_checked box12112_15_gram405_checked

private def box12112_15_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram402_right.bind (run row12112Orientation.signs 6 0x867376327283728192718132))).map Grid.toRows)
private def box12112_15_gram408_run0 : Option (Grid 12) := box12112_15_gram408_run0Rows.map Grid.ofRows
private theorem box12112_15_gram408_run0_eq : (box12112_15_gram402_right.bind (run row12112Orientation.signs 6 0x867376327283728192718132)) = box12112_15_gram408_run0 := by decide +kernel

private theorem box12112_15_gram408_run : box12112_15_gram402_right.bind (run row12112Orientation.signs 6 0x867376327283728192718132) = box12112_15_gram408_run0 :=
  box12112_15_gram408_run0_eq

private def box12112_15_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram408_run0 0 0 3 6 (3577526756434) false).map Grid.toRows)
private def box12112_15_gram408_left : Option (Grid 12) := box12112_15_gram408_leftRows.map Grid.ofRows
private theorem box12112_15_gram408_left_eq : splitChild? row12112Orientation.signs box12112_15_gram408_run0 0 0 3 6 (3577526756434) false = box12112_15_gram408_left := by decide +kernel

private def box12112_15_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram408_run0 0 0 3 6 (3577526756434) true).map Grid.toRows)
private def box12112_15_gram408_right : Option (Grid 12) := box12112_15_gram408_rightRows.map Grid.ofRows
private theorem box12112_15_gram408_right_eq : splitChild? row12112Orientation.signs box12112_15_gram408_run0 0 0 3 6 (3577526756434) true = box12112_15_gram408_right := by decide +kernel

private def box12112_15_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram408_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b2767683b26386326532))).map Grid.toRows)
private def box12112_15_gram409_run0 : Option (Grid 12) := box12112_15_gram409_run0Rows.map Grid.ofRows
private theorem box12112_15_gram409_run0_eq : (box12112_15_gram408_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b2767683b26386326532)) = box12112_15_gram409_run0 := by decide +kernel

private theorem box12112_15_gram409_run : box12112_15_gram408_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b2767683b26386326532) = box12112_15_gram409_run0 :=
  box12112_15_gram409_run0_eq

private def box12112_15_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram409_run0 0 0 2 8 (-79518198899638) false).map Grid.toRows)
private def box12112_15_gram409_left : Option (Grid 12) := box12112_15_gram409_leftRows.map Grid.ofRows
private theorem box12112_15_gram409_left_eq : splitChild? row12112Orientation.signs box12112_15_gram409_run0 0 0 2 8 (-79518198899638) false = box12112_15_gram409_left := by decide +kernel

private def box12112_15_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram409_run0 0 0 2 8 (-79518198899638) true).map Grid.toRows)
private def box12112_15_gram409_right : Option (Grid 12) := box12112_15_gram409_rightRows.map Grid.ofRows
private theorem box12112_15_gram409_right_eq : splitChild? row12112Orientation.signs box12112_15_gram409_run0 0 0 2 8 (-79518198899638) true = box12112_15_gram409_right := by decide +kernel

private def box12112_15_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram409_left.bind (run row12112Orientation.signs 24 0x72b1b271b1a5b563b263b372b321b1a5a194b563b2639182b372b172928672837183b263658253825182b37286328132))).map Grid.toRows)
private def box12112_15_gram410_run0 : Option (Grid 12) := box12112_15_gram410_run0Rows.map Grid.ofRows
private theorem box12112_15_gram410_run0_eq : (box12112_15_gram409_left.bind (run row12112Orientation.signs 24 0x72b1b271b1a5b563b263b372b321b1a5a194b563b2639182b372b172928672837183b263658253825182b37286328132)) = box12112_15_gram410_run0 := by decide +kernel

private theorem box12112_15_gram410_run : box12112_15_gram409_left.bind (run row12112Orientation.signs 24 0x72b1b271b1a5b563b263b372b321b1a5a194b563b2639182b372b172928672837183b263658253825182b37286328132) = box12112_15_gram410_run0 :=
  box12112_15_gram410_run0_eq

def box12112_15_gram410 : Tree 12 := .close 24 0x72b1b271b1a5b563b263b372b321b1a5a194b563b2639182b372b172928672837183b263658253825182b37286328132
private theorem box12112_15_gram410_checked : box12112_15_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram409_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram410_run (by decide +kernel)

private def box12112_15_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram409_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b2639182b38792867183b873b86365825382518286328132))).map Grid.toRows)
private def box12112_15_gram411_run0 : Option (Grid 12) := box12112_15_gram411_run0Rows.map Grid.ofRows
private theorem box12112_15_gram411_run0_eq : (box12112_15_gram409_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b2639182b38792867183b873b86365825382518286328132)) = box12112_15_gram411_run0 := by decide +kernel

private theorem box12112_15_gram411_run : box12112_15_gram409_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b2639182b38792867183b873b86365825382518286328132) = box12112_15_gram411_run0 :=
  box12112_15_gram411_run0_eq

def box12112_15_gram411 : Tree 12 := .close 16 0x21b7b1a5a194b563b2639182b38792867183b873b86365825382518286328132
private theorem box12112_15_gram411_checked : box12112_15_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram409_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram411_run (by decide +kernel)

def box12112_15_gram409 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b372b2767683b26386326532 2 8 (-79518198899638) box12112_15_gram410 box12112_15_gram411
private theorem box12112_15_gram409_checked : box12112_15_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram408_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram409_run box12112_15_gram409_left_eq box12112_15_gram409_right_eq box12112_15_gram410_checked box12112_15_gram411_checked

private def box12112_15_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram408_right.bind (run row12112Orientation.signs 7 0xb263b372b263b376768376326132))).map Grid.toRows)
private def box12112_15_gram412_run0 : Option (Grid 12) := box12112_15_gram412_run0Rows.map Grid.ofRows
private theorem box12112_15_gram412_run0_eq : (box12112_15_gram408_right.bind (run row12112Orientation.signs 7 0xb263b372b263b376768376326132)) = box12112_15_gram412_run0 := by decide +kernel

private theorem box12112_15_gram412_run : box12112_15_gram408_right.bind (run row12112Orientation.signs 7 0xb263b372b263b376768376326132) = box12112_15_gram412_run0 :=
  box12112_15_gram412_run0_eq

private def box12112_15_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram412_run0 0 0 2 8 (-79518198899638) false).map Grid.toRows)
private def box12112_15_gram412_left : Option (Grid 12) := box12112_15_gram412_leftRows.map Grid.ofRows
private theorem box12112_15_gram412_left_eq : splitChild? row12112Orientation.signs box12112_15_gram412_run0 0 0 2 8 (-79518198899638) false = box12112_15_gram412_left := by decide +kernel

private def box12112_15_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram412_run0 0 0 2 8 (-79518198899638) true).map Grid.toRows)
private def box12112_15_gram412_right : Option (Grid 12) := box12112_15_gram412_rightRows.map Grid.ofRows
private theorem box12112_15_gram412_right_eq : splitChild? row12112Orientation.signs box12112_15_gram412_run0 0 0 2 8 (-79518198899638) true = box12112_15_gram412_right := by decide +kernel

private def box12112_15_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram412_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a653a152a2b1a32151baa3b6b1a5b563b263a182b372b172a8b5b873b863b563b263b372a352a251a19472837183b2636582538291825182b37286328132))).map Grid.toRows)
private def box12112_15_gram413_run0 : Option (Grid 12) := box12112_15_gram413_run0Rows.map Grid.ofRows
private theorem box12112_15_gram413_run0_eq : (box12112_15_gram412_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a653a152a2b1a32151baa3b6b1a5b563b263a182b372b172a8b5b873b863b563b263b372a352a251a19472837183b2636582538291825182b37286328132)) = box12112_15_gram413_run0 := by decide +kernel

private def box12112_15_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram413_run0.bind (run row12112Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box12112_15_gram413_run32 : Option (Grid 12) := box12112_15_gram413_run32Rows.map Grid.ofRows
private theorem box12112_15_gram413_run32_eq : (box12112_15_gram413_run0.bind (run row12112Orientation.signs 1 0x61a4)) = box12112_15_gram413_run32 := by decide +kernel

private theorem box12112_15_gram413_run : box12112_15_gram412_left.bind (run row12112Orientation.signs 33 0x61a4a6b3a653a152a2b1a32151baa3b6b1a5b563b263a182b372b172a8b5b873b863b563b263b372a352a251a19472837183b2636582538291825182b37286328132) = box12112_15_gram413_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x61a4a6b3a653a152a2b1a32151baa3b6b1a5b563b263a182b372b172a8b5b873b863b563b263b372a352a251a19472837183b2636582538291825182b37286328132 box12112_15_gram413_run0_eq (box12112_15_gram413_run32_eq)

def box12112_15_gram413 : Tree 12 := .close 33 0x61a4a6b3a653a152a2b1a32151baa3b6b1a5b563b263a182b372b172a8b5b873b863b563b263b372a352a251a19472837183b2636582538291825182b37286328132
private theorem box12112_15_gram413_checked : box12112_15_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram412_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram413_run (by decide +kernel)

private def box12112_15_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram412_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b5639182b38792867183b873b86365825382518286328132))).map Grid.toRows)
private def box12112_15_gram414_run0 : Option (Grid 12) := box12112_15_gram414_run0Rows.map Grid.ofRows
private theorem box12112_15_gram414_run0_eq : (box12112_15_gram412_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b5639182b38792867183b873b86365825382518286328132)) = box12112_15_gram414_run0 := by decide +kernel

private theorem box12112_15_gram414_run : box12112_15_gram412_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a194b5639182b38792867183b873b86365825382518286328132) = box12112_15_gram414_run0 :=
  box12112_15_gram414_run0_eq

def box12112_15_gram414 : Tree 12 := .close 15 0x21b7b1a5a194b5639182b38792867183b873b86365825382518286328132
private theorem box12112_15_gram414_checked : box12112_15_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram414_run (by decide +kernel)

def box12112_15_gram412 : Tree 12 := .split 7 0xb263b372b263b376768376326132 2 8 (-79518198899638) box12112_15_gram413 box12112_15_gram414
private theorem box12112_15_gram412_checked : box12112_15_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram408_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram412_run box12112_15_gram412_left_eq box12112_15_gram412_right_eq box12112_15_gram413_checked box12112_15_gram414_checked

def box12112_15_gram408 : Tree 12 := .split 6 0x867376327283728192718132 3 6 (3577526756434) box12112_15_gram409 box12112_15_gram412
private theorem box12112_15_gram408_checked : box12112_15_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram402_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram408_run box12112_15_gram408_left_eq box12112_15_gram408_right_eq box12112_15_gram409_checked box12112_15_gram412_checked

def box12112_15_gram402 : Tree 12 := .split 2 0xb1626130 2 8 (-91084123580941) box12112_15_gram403 box12112_15_gram408
private theorem box12112_15_gram402_checked : box12112_15_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram394_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram402_run box12112_15_gram402_left_eq box12112_15_gram402_right_eq box12112_15_gram403_checked box12112_15_gram408_checked

def box12112_15_gram394 : Tree 12 := .split 2 0x72838132 3 6 (-8361672497565) box12112_15_gram395 box12112_15_gram402
private theorem box12112_15_gram394_checked : box12112_15_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram393_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram394_run box12112_15_gram394_left_eq box12112_15_gram394_right_eq box12112_15_gram395_checked box12112_15_gram402_checked

private def box12112_15_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram393_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132))).map Grid.toRows)
private def box12112_15_gram415_run0 : Option (Grid 12) := box12112_15_gram415_run0Rows.map Grid.ofRows
private theorem box12112_15_gram415_run0_eq : (box12112_15_gram393_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132)) = box12112_15_gram415_run0 := by decide +kernel

private theorem box12112_15_gram415_run : box12112_15_gram393_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132) = box12112_15_gram415_run0 :=
  box12112_15_gram415_run0_eq

def box12112_15_gram415 : Tree 12 := .close 11 0x43204398428593629271842192864285728386528132
private theorem box12112_15_gram415_checked : box12112_15_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram415_run (by decide +kernel)

def box12112_15_gram393 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-67952274218334) box12112_15_gram394 box12112_15_gram415
private theorem box12112_15_gram393_checked : box12112_15_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram383_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram393_run box12112_15_gram393_left_eq box12112_15_gram393_right_eq box12112_15_gram394_checked box12112_15_gram415_checked

def box12112_15_gram383 : Tree 12 := .split 14 0x32102130421032102130321021303210213032102130321072302130 3 6 (-32240071005564) box12112_15_gram384 box12112_15_gram393
theorem box12112_15_gram383_checked : box12112_15_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram263_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram383_run box12112_15_gram383_left_eq box12112_15_gram383_right_eq box12112_15_gram384_checked box12112_15_gram393_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
