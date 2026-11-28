module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram413_right.bind (run row12112Orientation.signs 16 0x2130321021303210213032102130321021303210213042103210213032102130))).map Grid.toRows)
private def box12112_31_gram705_run0 : Option (Grid 12) := box12112_31_gram705_run0Rows.map Grid.ofRows
private theorem box12112_31_gram705_run0_eq : (box12112_31_gram413_right.bind (run row12112Orientation.signs 16 0x2130321021303210213032102130321021303210213042103210213032102130)) = box12112_31_gram705_run0 := by decide +kernel

private theorem box12112_31_gram705_run : box12112_31_gram413_right.bind (run row12112Orientation.signs 16 0x2130321021303210213032102130321021303210213042103210213032102130) = box12112_31_gram705_run0 :=
  box12112_31_gram705_run0_eq

private def box12112_31_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram705_run0 0 0 3 6 (-24577627551323) false).map Grid.toRows)
private def box12112_31_gram705_left : Option (Grid 12) := box12112_31_gram705_leftRows.map Grid.ofRows
private theorem box12112_31_gram705_left_eq : splitChild? row12112Orientation.signs box12112_31_gram705_run0 0 0 3 6 (-24577627551323) false = box12112_31_gram705_left := by decide +kernel

private def box12112_31_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram705_run0 0 0 3 6 (-24577627551323) true).map Grid.toRows)
private def box12112_31_gram705_right : Option (Grid 12) := box12112_31_gram705_rightRows.map Grid.ofRows
private theorem box12112_31_gram705_right_eq : splitChild? row12112Orientation.signs box12112_31_gram705_run0 0 0 3 6 (-24577627551323) true = box12112_31_gram705_right := by decide +kernel

private theorem box12112_31_gram706_run : box12112_31_gram705_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram705_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram705_left

private def box12112_31_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram705_left 0 0 2 8 (-75244292508353) false).map Grid.toRows)
private def box12112_31_gram706_left : Option (Grid 12) := box12112_31_gram706_leftRows.map Grid.ofRows
private theorem box12112_31_gram706_left_eq : splitChild? row12112Orientation.signs box12112_31_gram705_left 0 0 2 8 (-75244292508353) false = box12112_31_gram706_left := by decide +kernel

private def box12112_31_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram705_left 0 0 2 8 (-75244292508353) true).map Grid.toRows)
private def box12112_31_gram706_right : Option (Grid 12) := box12112_31_gram706_rightRows.map Grid.ofRows
private theorem box12112_31_gram706_right_eq : splitChild? row12112Orientation.signs box12112_31_gram705_left 0 0 2 8 (-75244292508353) true = box12112_31_gram706_right := by decide +kernel

private def box12112_31_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram706_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_31_gram707_run0 : Option (Grid 12) := box12112_31_gram707_run0Rows.map Grid.ofRows
private theorem box12112_31_gram707_run0_eq : (box12112_31_gram706_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_31_gram707_run0 := by decide +kernel

private theorem box12112_31_gram707_run : box12112_31_gram706_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_31_gram707_run0 :=
  box12112_31_gram707_run0_eq

private def box12112_31_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram707_run0 0 0 3 6 (-47984753583100) false).map Grid.toRows)
private def box12112_31_gram707_left : Option (Grid 12) := box12112_31_gram707_leftRows.map Grid.ofRows
private theorem box12112_31_gram707_left_eq : splitChild? row12112Orientation.signs box12112_31_gram707_run0 0 0 3 6 (-47984753583100) false = box12112_31_gram707_left := by decide +kernel

private def box12112_31_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram707_run0 0 0 3 6 (-47984753583100) true).map Grid.toRows)
private def box12112_31_gram707_right : Option (Grid 12) := box12112_31_gram707_rightRows.map Grid.ofRows
private theorem box12112_31_gram707_right_eq : splitChild? row12112Orientation.signs box12112_31_gram707_run0 0 0 3 6 (-47984753583100) true = box12112_31_gram707_right := by decide +kernel

private def box12112_31_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram707_left.bind (run row12112Orientation.signs 5 0x82968673827372638632))).map Grid.toRows)
private def box12112_31_gram708_run0 : Option (Grid 12) := box12112_31_gram708_run0Rows.map Grid.ofRows
private theorem box12112_31_gram708_run0_eq : (box12112_31_gram707_left.bind (run row12112Orientation.signs 5 0x82968673827372638632)) = box12112_31_gram708_run0 := by decide +kernel

private theorem box12112_31_gram708_run : box12112_31_gram707_left.bind (run row12112Orientation.signs 5 0x82968673827372638632) = box12112_31_gram708_run0 :=
  box12112_31_gram708_run0_eq

def box12112_31_gram708 : Tree 12 := .close 5 0x82968673827372638632
private theorem box12112_31_gram708_checked : box12112_31_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram707_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram708_run (by decide +kernel)

private def box12112_31_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram707_right.bind (run row12112Orientation.signs 6 0x956271329271867372636532))).map Grid.toRows)
private def box12112_31_gram709_run0 : Option (Grid 12) := box12112_31_gram709_run0Rows.map Grid.ofRows
private theorem box12112_31_gram709_run0_eq : (box12112_31_gram707_right.bind (run row12112Orientation.signs 6 0x956271329271867372636532)) = box12112_31_gram709_run0 := by decide +kernel

private theorem box12112_31_gram709_run : box12112_31_gram707_right.bind (run row12112Orientation.signs 6 0x956271329271867372636532) = box12112_31_gram709_run0 :=
  box12112_31_gram709_run0_eq

private def box12112_31_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram709_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram709_left : Option (Grid 12) := box12112_31_gram709_leftRows.map Grid.ofRows
private theorem box12112_31_gram709_left_eq : splitChild? row12112Orientation.signs box12112_31_gram709_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram709_left := by decide +kernel

private def box12112_31_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram709_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram709_right : Option (Grid 12) := box12112_31_gram709_rightRows.map Grid.ofRows
private theorem box12112_31_gram709_right_eq : splitChild? row12112Orientation.signs box12112_31_gram709_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram709_right := by decide +kernel

private def box12112_31_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram709_left.bind (run row12112Orientation.signs 3 0x928692858632))).map Grid.toRows)
private def box12112_31_gram710_run0 : Option (Grid 12) := box12112_31_gram710_run0Rows.map Grid.ofRows
private theorem box12112_31_gram710_run0_eq : (box12112_31_gram709_left.bind (run row12112Orientation.signs 3 0x928692858632)) = box12112_31_gram710_run0 := by decide +kernel

private theorem box12112_31_gram710_run : box12112_31_gram709_left.bind (run row12112Orientation.signs 3 0x928692858632) = box12112_31_gram710_run0 :=
  box12112_31_gram710_run0_eq

def box12112_31_gram710 : Tree 12 := .close 3 0x928692858632
private theorem box12112_31_gram710_checked : box12112_31_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram709_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram710_run (by decide +kernel)

private def box12112_31_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram709_right.bind (run row12112Orientation.signs 11 0x82969285958295628632829686328296927191729286))).map Grid.toRows)
private def box12112_31_gram711_run0 : Option (Grid 12) := box12112_31_gram711_run0Rows.map Grid.ofRows
private theorem box12112_31_gram711_run0_eq : (box12112_31_gram709_right.bind (run row12112Orientation.signs 11 0x82969285958295628632829686328296927191729286)) = box12112_31_gram711_run0 := by decide +kernel

private theorem box12112_31_gram711_run : box12112_31_gram709_right.bind (run row12112Orientation.signs 11 0x82969285958295628632829686328296927191729286) = box12112_31_gram711_run0 :=
  box12112_31_gram711_run0_eq

def box12112_31_gram711 : Tree 12 := .close 11 0x82969285958295628632829686328296927191729286
private theorem box12112_31_gram711_checked : box12112_31_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram709_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram711_run (by decide +kernel)

def box12112_31_gram709 : Tree 12 := .split 6 0x956271329271867372636532 2 8 (-97653386698534) box12112_31_gram710 box12112_31_gram711
private theorem box12112_31_gram709_checked : box12112_31_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram707_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram709_run box12112_31_gram709_left_eq box12112_31_gram709_right_eq box12112_31_gram710_checked box12112_31_gram711_checked

def box12112_31_gram707 : Tree 12 := .split 3 0x927172838632 3 6 (-47984753583100) box12112_31_gram708 box12112_31_gram709
private theorem box12112_31_gram707_checked : box12112_31_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram706_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram707_run box12112_31_gram707_left_eq box12112_31_gram707_right_eq box12112_31_gram708_checked box12112_31_gram709_checked

private def box12112_31_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram706_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_31_gram712_run0 : Option (Grid 12) := box12112_31_gram712_run0Rows.map Grid.ofRows
private theorem box12112_31_gram712_run0_eq : (box12112_31_gram706_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_31_gram712_run0 := by decide +kernel

private theorem box12112_31_gram712_run : box12112_31_gram706_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_31_gram712_run0 :=
  box12112_31_gram712_run0_eq

def box12112_31_gram712 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_31_gram712_checked : box12112_31_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram706_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram712_run (by decide +kernel)

def box12112_31_gram706 : Tree 12 := .split 0 0x0 2 8 (-75244292508353) box12112_31_gram707 box12112_31_gram712
private theorem box12112_31_gram706_checked : box12112_31_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram705_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram706_run box12112_31_gram706_left_eq box12112_31_gram706_right_eq box12112_31_gram707_checked box12112_31_gram712_checked

private def box12112_31_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram705_right.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_31_gram713_run0 : Option (Grid 12) := box12112_31_gram713_run0Rows.map Grid.ofRows
private theorem box12112_31_gram713_run0_eq : (box12112_31_gram705_right.bind (run row12112Orientation.signs 1 0x6032)) = box12112_31_gram713_run0 := by decide +kernel

private theorem box12112_31_gram713_run : box12112_31_gram705_right.bind (run row12112Orientation.signs 1 0x6032) = box12112_31_gram713_run0 :=
  box12112_31_gram713_run0_eq

private def box12112_31_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram713_run0 0 0 2 8 (-75244292508353) false).map Grid.toRows)
private def box12112_31_gram713_left : Option (Grid 12) := box12112_31_gram713_leftRows.map Grid.ofRows
private theorem box12112_31_gram713_left_eq : splitChild? row12112Orientation.signs box12112_31_gram713_run0 0 0 2 8 (-75244292508353) false = box12112_31_gram713_left := by decide +kernel

private def box12112_31_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram713_run0 0 0 2 8 (-75244292508353) true).map Grid.toRows)
private def box12112_31_gram713_right : Option (Grid 12) := box12112_31_gram713_rightRows.map Grid.ofRows
private theorem box12112_31_gram713_right_eq : splitChild? row12112Orientation.signs box12112_31_gram713_run0 0 0 2 8 (-75244292508353) true = box12112_31_gram713_right := by decide +kernel

private def box12112_31_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram713_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_31_gram714_run0 : Option (Grid 12) := box12112_31_gram714_run0Rows.map Grid.ofRows
private theorem box12112_31_gram714_run0_eq : (box12112_31_gram713_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_31_gram714_run0 := by decide +kernel

private theorem box12112_31_gram714_run : box12112_31_gram713_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_31_gram714_run0 :=
  box12112_31_gram714_run0_eq

private def box12112_31_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram714_run0 0 0 3 6 (-1170501519546) false).map Grid.toRows)
private def box12112_31_gram714_left : Option (Grid 12) := box12112_31_gram714_leftRows.map Grid.ofRows
private theorem box12112_31_gram714_left_eq : splitChild? row12112Orientation.signs box12112_31_gram714_run0 0 0 3 6 (-1170501519546) false = box12112_31_gram714_left := by decide +kernel

private def box12112_31_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram714_run0 0 0 3 6 (-1170501519546) true).map Grid.toRows)
private def box12112_31_gram714_right : Option (Grid 12) := box12112_31_gram714_rightRows.map Grid.ofRows
private theorem box12112_31_gram714_right_eq : splitChild? row12112Orientation.signs box12112_31_gram714_run0 0 0 3 6 (-1170501519546) true = box12112_31_gram714_right := by decide +kernel

private def box12112_31_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram714_left.bind (run row12112Orientation.signs 9 0x927191839362927191839362927186737263))).map Grid.toRows)
private def box12112_31_gram715_run0 : Option (Grid 12) := box12112_31_gram715_run0Rows.map Grid.ofRows
private theorem box12112_31_gram715_run0_eq : (box12112_31_gram714_left.bind (run row12112Orientation.signs 9 0x927191839362927191839362927186737263)) = box12112_31_gram715_run0 := by decide +kernel

private theorem box12112_31_gram715_run : box12112_31_gram714_left.bind (run row12112Orientation.signs 9 0x927191839362927191839362927186737263) = box12112_31_gram715_run0 :=
  box12112_31_gram715_run0_eq

private def box12112_31_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram715_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram715_left : Option (Grid 12) := box12112_31_gram715_leftRows.map Grid.ofRows
private theorem box12112_31_gram715_left_eq : splitChild? row12112Orientation.signs box12112_31_gram715_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram715_left := by decide +kernel

private def box12112_31_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram715_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram715_right : Option (Grid 12) := box12112_31_gram715_rightRows.map Grid.ofRows
private theorem box12112_31_gram715_right_eq : splitChild? row12112Orientation.signs box12112_31_gram715_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram715_right := by decide +kernel

private def box12112_31_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram715_left.bind (run row12112Orientation.signs 9 0x986286329271829692867283918386328132))).map Grid.toRows)
private def box12112_31_gram716_run0 : Option (Grid 12) := box12112_31_gram716_run0Rows.map Grid.ofRows
private theorem box12112_31_gram716_run0_eq : (box12112_31_gram715_left.bind (run row12112Orientation.signs 9 0x986286329271829692867283918386328132)) = box12112_31_gram716_run0 := by decide +kernel

private theorem box12112_31_gram716_run : box12112_31_gram715_left.bind (run row12112Orientation.signs 9 0x986286329271829692867283918386328132) = box12112_31_gram716_run0 :=
  box12112_31_gram716_run0_eq

def box12112_31_gram716 : Tree 12 := .close 9 0x986286329271829692867283918386328132
private theorem box12112_31_gram716_checked : box12112_31_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram715_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram716_run (by decide +kernel)

private def box12112_31_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram715_right.bind (run row12112Orientation.signs 2 0x40214285))).map Grid.toRows)
private def box12112_31_gram717_run0 : Option (Grid 12) := box12112_31_gram717_run0Rows.map Grid.ofRows
private theorem box12112_31_gram717_run0_eq : (box12112_31_gram715_right.bind (run row12112Orientation.signs 2 0x40214285)) = box12112_31_gram717_run0 := by decide +kernel

private theorem box12112_31_gram717_run : box12112_31_gram715_right.bind (run row12112Orientation.signs 2 0x40214285) = box12112_31_gram717_run0 :=
  box12112_31_gram717_run0_eq

private def box12112_31_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram717_run0 0 0 3 6 (-12874064535435) false).map Grid.toRows)
private def box12112_31_gram717_left : Option (Grid 12) := box12112_31_gram717_leftRows.map Grid.ofRows
private theorem box12112_31_gram717_left_eq : splitChild? row12112Orientation.signs box12112_31_gram717_run0 0 0 3 6 (-12874064535435) false = box12112_31_gram717_left := by decide +kernel

private def box12112_31_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram717_run0 0 0 3 6 (-12874064535435) true).map Grid.toRows)
private def box12112_31_gram717_right : Option (Grid 12) := box12112_31_gram717_rightRows.map Grid.ofRows
private theorem box12112_31_gram717_right_eq : splitChild? row12112Orientation.signs box12112_31_gram717_run0 0 0 3 6 (-12874064535435) true = box12112_31_gram717_right := by decide +kernel

private def box12112_31_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram717_left.bind (run row12112Orientation.signs 6 0x867393626532613261304310))).map Grid.toRows)
private def box12112_31_gram718_run0 : Option (Grid 12) := box12112_31_gram718_run0Rows.map Grid.ofRows
private theorem box12112_31_gram718_run0_eq : (box12112_31_gram717_left.bind (run row12112Orientation.signs 6 0x867393626532613261304310)) = box12112_31_gram718_run0 := by decide +kernel

private theorem box12112_31_gram718_run : box12112_31_gram717_left.bind (run row12112Orientation.signs 6 0x867393626532613261304310) = box12112_31_gram718_run0 :=
  box12112_31_gram718_run0_eq

private def box12112_31_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram718_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram718_left : Option (Grid 12) := box12112_31_gram718_leftRows.map Grid.ofRows
private theorem box12112_31_gram718_left_eq : splitChild? row12112Orientation.signs box12112_31_gram718_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram718_left := by decide +kernel

private def box12112_31_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram718_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram718_right : Option (Grid 12) := box12112_31_gram718_rightRows.map Grid.ofRows
private theorem box12112_31_gram718_right_eq : splitChild? row12112Orientation.signs box12112_31_gram718_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram718_right := by decide +kernel

private def box12112_31_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram718_left.bind (run row12112Orientation.signs 11 0x92869285869295829562927192867283918386328132))).map Grid.toRows)
private def box12112_31_gram719_run0 : Option (Grid 12) := box12112_31_gram719_run0Rows.map Grid.ofRows
private theorem box12112_31_gram719_run0_eq : (box12112_31_gram718_left.bind (run row12112Orientation.signs 11 0x92869285869295829562927192867283918386328132)) = box12112_31_gram719_run0 := by decide +kernel

private theorem box12112_31_gram719_run : box12112_31_gram718_left.bind (run row12112Orientation.signs 11 0x92869285869295829562927192867283918386328132) = box12112_31_gram719_run0 :=
  box12112_31_gram719_run0_eq

def box12112_31_gram719 : Tree 12 := .close 11 0x92869285869295829562927192867283918386328132
private theorem box12112_31_gram719_checked : box12112_31_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram718_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram719_run (by decide +kernel)

private def box12112_31_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram718_right.bind (run row12112Orientation.signs 18 0x916464829182863242818421423086734063845376328132403143218130428572838032))).map Grid.toRows)
private def box12112_31_gram720_run0 : Option (Grid 12) := box12112_31_gram720_run0Rows.map Grid.ofRows
private theorem box12112_31_gram720_run0_eq : (box12112_31_gram718_right.bind (run row12112Orientation.signs 18 0x916464829182863242818421423086734063845376328132403143218130428572838032)) = box12112_31_gram720_run0 := by decide +kernel

private theorem box12112_31_gram720_run : box12112_31_gram718_right.bind (run row12112Orientation.signs 18 0x916464829182863242818421423086734063845376328132403143218130428572838032) = box12112_31_gram720_run0 :=
  box12112_31_gram720_run0_eq

def box12112_31_gram720 : Tree 12 := .close 18 0x916464829182863242818421423086734063845376328132403143218130428572838032
private theorem box12112_31_gram720_checked : box12112_31_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram718_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram720_run (by decide +kernel)

def box12112_31_gram718 : Tree 12 := .split 6 0x867393626532613261304310 2 8 (-86448839603444) box12112_31_gram719 box12112_31_gram720
private theorem box12112_31_gram718_checked : box12112_31_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram717_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram718_run box12112_31_gram718_left_eq box12112_31_gram718_right_eq box12112_31_gram719_checked box12112_31_gram720_checked

private def box12112_31_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram717_right.bind (run row12112Orientation.signs 8 0x42104031613043108673603240314310))).map Grid.toRows)
private def box12112_31_gram721_run0 : Option (Grid 12) := box12112_31_gram721_run0Rows.map Grid.ofRows
private theorem box12112_31_gram721_run0_eq : (box12112_31_gram717_right.bind (run row12112Orientation.signs 8 0x42104031613043108673603240314310)) = box12112_31_gram721_run0 := by decide +kernel

private theorem box12112_31_gram721_run : box12112_31_gram717_right.bind (run row12112Orientation.signs 8 0x42104031613043108673603240314310) = box12112_31_gram721_run0 :=
  box12112_31_gram721_run0_eq

private def box12112_31_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram721_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram721_left : Option (Grid 12) := box12112_31_gram721_leftRows.map Grid.ofRows
private theorem box12112_31_gram721_left_eq : splitChild? row12112Orientation.signs box12112_31_gram721_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram721_left := by decide +kernel

private def box12112_31_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram721_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram721_right : Option (Grid 12) := box12112_31_gram721_rightRows.map Grid.ofRows
private theorem box12112_31_gram721_right_eq : splitChild? row12112Orientation.signs box12112_31_gram721_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram721_right := by decide +kernel

private def box12112_31_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram721_left.bind (run row12112Orientation.signs 26 0x80968063869286329071902182969286718381638632869082969271907190319183706393629271928676837283918386328132))).map Grid.toRows)
private def box12112_31_gram722_run0 : Option (Grid 12) := box12112_31_gram722_run0Rows.map Grid.ofRows
private theorem box12112_31_gram722_run0_eq : (box12112_31_gram721_left.bind (run row12112Orientation.signs 26 0x80968063869286329071902182969286718381638632869082969271907190319183706393629271928676837283918386328132)) = box12112_31_gram722_run0 := by decide +kernel

private theorem box12112_31_gram722_run : box12112_31_gram721_left.bind (run row12112Orientation.signs 26 0x80968063869286329071902182969286718381638632869082969271907190319183706393629271928676837283918386328132) = box12112_31_gram722_run0 :=
  box12112_31_gram722_run0_eq

def box12112_31_gram722 : Tree 12 := .close 26 0x80968063869286329071902182969286718381638632869082969271907190319183706393629271928676837283918386328132
private theorem box12112_31_gram722_checked : box12112_31_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram721_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram722_run (by decide +kernel)

private def box12112_31_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram721_right.bind (run row12112Orientation.signs 14 0x32616194648386738453918276326432813243218130428572838032))).map Grid.toRows)
private def box12112_31_gram723_run0 : Option (Grid 12) := box12112_31_gram723_run0Rows.map Grid.ofRows
private theorem box12112_31_gram723_run0_eq : (box12112_31_gram721_right.bind (run row12112Orientation.signs 14 0x32616194648386738453918276326432813243218130428572838032)) = box12112_31_gram723_run0 := by decide +kernel

private theorem box12112_31_gram723_run : box12112_31_gram721_right.bind (run row12112Orientation.signs 14 0x32616194648386738453918276326432813243218130428572838032) = box12112_31_gram723_run0 :=
  box12112_31_gram723_run0_eq

def box12112_31_gram723 : Tree 12 := .close 14 0x32616194648386738453918276326432813243218130428572838032
private theorem box12112_31_gram723_checked : box12112_31_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram721_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram723_run (by decide +kernel)

def box12112_31_gram721 : Tree 12 := .split 8 0x42104031613043108673603240314310 2 8 (-86448839603444) box12112_31_gram722 box12112_31_gram723
private theorem box12112_31_gram721_checked : box12112_31_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram717_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram721_run box12112_31_gram721_left_eq box12112_31_gram721_right_eq box12112_31_gram722_checked box12112_31_gram723_checked

def box12112_31_gram717 : Tree 12 := .split 2 0x40214285 3 6 (-12874064535435) box12112_31_gram718 box12112_31_gram721
private theorem box12112_31_gram717_checked : box12112_31_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram715_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram717_run box12112_31_gram717_left_eq box12112_31_gram717_right_eq box12112_31_gram718_checked box12112_31_gram721_checked

def box12112_31_gram715 : Tree 12 := .split 9 0x927191839362927191839362927186737263 2 8 (-97653386698534) box12112_31_gram716 box12112_31_gram717
private theorem box12112_31_gram715_checked : box12112_31_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram714_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram715_run box12112_31_gram715_left_eq box12112_31_gram715_right_eq box12112_31_gram716_checked box12112_31_gram717_checked

private def box12112_31_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram714_right.bind (run row12112Orientation.signs 5 0x93629271867372636130))).map Grid.toRows)
private def box12112_31_gram724_run0 : Option (Grid 12) := box12112_31_gram724_run0Rows.map Grid.ofRows
private theorem box12112_31_gram724_run0_eq : (box12112_31_gram714_right.bind (run row12112Orientation.signs 5 0x93629271867372636130)) = box12112_31_gram724_run0 := by decide +kernel

private theorem box12112_31_gram724_run : box12112_31_gram714_right.bind (run row12112Orientation.signs 5 0x93629271867372636130) = box12112_31_gram724_run0 :=
  box12112_31_gram724_run0_eq

private def box12112_31_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram724_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram724_left : Option (Grid 12) := box12112_31_gram724_leftRows.map Grid.ofRows
private theorem box12112_31_gram724_left_eq : splitChild? row12112Orientation.signs box12112_31_gram724_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram724_left := by decide +kernel

private def box12112_31_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram724_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram724_right : Option (Grid 12) := box12112_31_gram724_rightRows.map Grid.ofRows
private theorem box12112_31_gram724_right_eq : splitChild? row12112Orientation.signs box12112_31_gram724_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram724_right := by decide +kernel

private def box12112_31_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram724_left.bind (run row12112Orientation.signs 9 0x829686328296927192867283918386328132))).map Grid.toRows)
private def box12112_31_gram725_run0 : Option (Grid 12) := box12112_31_gram725_run0Rows.map Grid.ofRows
private theorem box12112_31_gram725_run0_eq : (box12112_31_gram724_left.bind (run row12112Orientation.signs 9 0x829686328296927192867283918386328132)) = box12112_31_gram725_run0 := by decide +kernel

private theorem box12112_31_gram725_run : box12112_31_gram724_left.bind (run row12112Orientation.signs 9 0x829686328296927192867283918386328132) = box12112_31_gram725_run0 :=
  box12112_31_gram725_run0_eq

def box12112_31_gram725 : Tree 12 := .close 9 0x829686328296927192867283918386328132
private theorem box12112_31_gram725_checked : box12112_31_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram724_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram725_run (by decide +kernel)

private def box12112_31_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram724_right.bind (run row12112Orientation.signs 12 0x403143104031431040314310403143104031431040214285))).map Grid.toRows)
private def box12112_31_gram726_run0 : Option (Grid 12) := box12112_31_gram726_run0Rows.map Grid.ofRows
private theorem box12112_31_gram726_run0_eq : (box12112_31_gram724_right.bind (run row12112Orientation.signs 12 0x403143104031431040314310403143104031431040214285)) = box12112_31_gram726_run0 := by decide +kernel

private theorem box12112_31_gram726_run : box12112_31_gram724_right.bind (run row12112Orientation.signs 12 0x403143104031431040314310403143104031431040214285) = box12112_31_gram726_run0 :=
  box12112_31_gram726_run0_eq

private def box12112_31_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram726_run0 0 0 3 6 (10533061496342) false).map Grid.toRows)
private def box12112_31_gram726_left : Option (Grid 12) := box12112_31_gram726_leftRows.map Grid.ofRows
private theorem box12112_31_gram726_left_eq : splitChild? row12112Orientation.signs box12112_31_gram726_run0 0 0 3 6 (10533061496342) false = box12112_31_gram726_left := by decide +kernel

private def box12112_31_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram726_run0 0 0 3 6 (10533061496342) true).map Grid.toRows)
private def box12112_31_gram726_right : Option (Grid 12) := box12112_31_gram726_rightRows.map Grid.ofRows
private theorem box12112_31_gram726_right_eq : splitChild? row12112Orientation.signs box12112_31_gram726_run0 0 0 3 6 (10533061496342) true = box12112_31_gram726_right := by decide +kernel

private def box12112_31_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram726_left.bind (run row12112Orientation.signs 11 0x42104031431040314310867372636132603240314310))).map Grid.toRows)
private def box12112_31_gram727_run0 : Option (Grid 12) := box12112_31_gram727_run0Rows.map Grid.ofRows
private theorem box12112_31_gram727_run0_eq : (box12112_31_gram726_left.bind (run row12112Orientation.signs 11 0x42104031431040314310867372636132603240314310)) = box12112_31_gram727_run0 := by decide +kernel

private theorem box12112_31_gram727_run : box12112_31_gram726_left.bind (run row12112Orientation.signs 11 0x42104031431040314310867372636132603240314310) = box12112_31_gram727_run0 :=
  box12112_31_gram727_run0_eq

private def box12112_31_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram727_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram727_left : Option (Grid 12) := box12112_31_gram727_leftRows.map Grid.ofRows
private theorem box12112_31_gram727_left_eq : splitChild? row12112Orientation.signs box12112_31_gram727_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram727_left := by decide +kernel

private def box12112_31_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram727_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram727_right : Option (Grid 12) := box12112_31_gram727_rightRows.map Grid.ofRows
private theorem box12112_31_gram727_right_eq : splitChild? row12112Orientation.signs box12112_31_gram727_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram727_right := by decide +kernel

private def box12112_31_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram727_left.bind (run row12112Orientation.signs 28 0x9183906393629286768390718690918390639362927192869071869091839063936292719071918370639362906292867683728386328132))).map Grid.toRows)
private def box12112_31_gram728_run0 : Option (Grid 12) := box12112_31_gram728_run0Rows.map Grid.ofRows
private theorem box12112_31_gram728_run0_eq : (box12112_31_gram727_left.bind (run row12112Orientation.signs 28 0x9183906393629286768390718690918390639362927192869071869091839063936292719071918370639362906292867683728386328132)) = box12112_31_gram728_run0 := by decide +kernel

private theorem box12112_31_gram728_run : box12112_31_gram727_left.bind (run row12112Orientation.signs 28 0x9183906393629286768390718690918390639362927192869071869091839063936292719071918370639362906292867683728386328132) = box12112_31_gram728_run0 :=
  box12112_31_gram728_run0_eq

private def box12112_31_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram728_run0 0 0 2 3 (99576716078517) false).map Grid.toRows)
private def box12112_31_gram728_left : Option (Grid 12) := box12112_31_gram728_leftRows.map Grid.ofRows
private theorem box12112_31_gram728_left_eq : splitChild? row12112Orientation.signs box12112_31_gram728_run0 0 0 2 3 (99576716078517) false = box12112_31_gram728_left := by decide +kernel

private def box12112_31_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram728_run0 0 0 2 3 (99576716078517) true).map Grid.toRows)
private def box12112_31_gram728_right : Option (Grid 12) := box12112_31_gram728_rightRows.map Grid.ofRows
private theorem box12112_31_gram728_right_eq : splitChild? row12112Orientation.signs box12112_31_gram728_run0 0 0 2 3 (99576716078517) true = box12112_31_gram728_right := by decide +kernel

private def box12112_31_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram728_left.bind (run row12112Orientation.signs 26 0x10434382847274324261326143216430423042969286619474836483728372634063845386326432613292714031432186902130))).map Grid.toRows)
private def box12112_31_gram729_run0 : Option (Grid 12) := box12112_31_gram729_run0Rows.map Grid.ofRows
private theorem box12112_31_gram729_run0_eq : (box12112_31_gram728_left.bind (run row12112Orientation.signs 26 0x10434382847274324261326143216430423042969286619474836483728372634063845386326432613292714031432186902130)) = box12112_31_gram729_run0 := by decide +kernel

private theorem box12112_31_gram729_run : box12112_31_gram728_left.bind (run row12112Orientation.signs 26 0x10434382847274324261326143216430423042969286619474836483728372634063845386326432613292714031432186902130) = box12112_31_gram729_run0 :=
  box12112_31_gram729_run0_eq

def box12112_31_gram729 : Tree 12 := .close 26 0x10434382847274324261326143216430423042969286619474836483728372634063845386326432613292714031432186902130
private theorem box12112_31_gram729_checked : box12112_31_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram728_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram729_run (by decide +kernel)

private def box12112_31_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram728_right.bind (run row12112Orientation.signs 9 0x986286329271829692867283863292712130))).map Grid.toRows)
private def box12112_31_gram730_run0 : Option (Grid 12) := box12112_31_gram730_run0Rows.map Grid.ofRows
private theorem box12112_31_gram730_run0_eq : (box12112_31_gram728_right.bind (run row12112Orientation.signs 9 0x986286329271829692867283863292712130)) = box12112_31_gram730_run0 := by decide +kernel

private theorem box12112_31_gram730_run : box12112_31_gram728_right.bind (run row12112Orientation.signs 9 0x986286329271829692867283863292712130) = box12112_31_gram730_run0 :=
  box12112_31_gram730_run0_eq

def box12112_31_gram730 : Tree 12 := .close 9 0x986286329271829692867283863292712130
private theorem box12112_31_gram730_checked : box12112_31_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram728_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram730_run (by decide +kernel)

def box12112_31_gram728 : Tree 12 := .split 28 0x9183906393629286768390718690918390639362927192869071869091839063936292719071918370639362906292867683728386328132 2 3 (99576716078517) box12112_31_gram729 box12112_31_gram730
private theorem box12112_31_gram728_checked : box12112_31_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram727_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram728_run box12112_31_gram728_left_eq box12112_31_gram728_right_eq box12112_31_gram729_checked box12112_31_gram730_checked

private def box12112_31_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram727_right.bind (run row12112Orientation.signs 24 0x816286328132326186418421632164304230619464838673845391827632643281324031432181304285728391838032))).map Grid.toRows)
private def box12112_31_gram731_run0 : Option (Grid 12) := box12112_31_gram731_run0Rows.map Grid.ofRows
private theorem box12112_31_gram731_run0_eq : (box12112_31_gram727_right.bind (run row12112Orientation.signs 24 0x816286328132326186418421632164304230619464838673845391827632643281324031432181304285728391838032)) = box12112_31_gram731_run0 := by decide +kernel

private theorem box12112_31_gram731_run : box12112_31_gram727_right.bind (run row12112Orientation.signs 24 0x816286328132326186418421632164304230619464838673845391827632643281324031432181304285728391838032) = box12112_31_gram731_run0 :=
  box12112_31_gram731_run0_eq

def box12112_31_gram731 : Tree 12 := .close 24 0x816286328132326186418421632164304230619464838673845391827632643281324031432181304285728391838032
private theorem box12112_31_gram731_checked : box12112_31_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram727_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram731_run (by decide +kernel)

def box12112_31_gram727 : Tree 12 := .split 11 0x42104031431040314310867372636132603240314310 2 8 (-86448839603444) box12112_31_gram728 box12112_31_gram731
private theorem box12112_31_gram727_checked : box12112_31_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram726_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram727_run box12112_31_gram727_left_eq box12112_31_gram727_right_eq box12112_31_gram728_checked box12112_31_gram731_checked

private theorem box12112_31_gram732_run : box12112_31_gram726_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram726_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram726_right

private def box12112_31_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram726_right 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram732_left : Option (Grid 12) := box12112_31_gram732_leftRows.map Grid.ofRows
private theorem box12112_31_gram732_left_eq : splitChild? row12112Orientation.signs box12112_31_gram726_right 0 0 2 8 (-86448839603444) false = box12112_31_gram732_left := by decide +kernel

private def box12112_31_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram726_right 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram732_right : Option (Grid 12) := box12112_31_gram732_rightRows.map Grid.ofRows
private theorem box12112_31_gram732_right_eq : splitChild? row12112Orientation.signs box12112_31_gram726_right 0 0 2 8 (-86448839603444) true = box12112_31_gram732_right := by decide +kernel

private theorem box12112_31_gram733_run : box12112_31_gram732_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram732_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram732_left

private def box12112_31_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram732_left 0 0 2 3 (99576716078517) false).map Grid.toRows)
private def box12112_31_gram733_left : Option (Grid 12) := box12112_31_gram733_leftRows.map Grid.ofRows
private theorem box12112_31_gram733_left_eq : splitChild? row12112Orientation.signs box12112_31_gram732_left 0 0 2 3 (99576716078517) false = box12112_31_gram733_left := by decide +kernel

private def box12112_31_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram732_left 0 0 2 3 (99576716078517) true).map Grid.toRows)
private def box12112_31_gram733_right : Option (Grid 12) := box12112_31_gram733_rightRows.map Grid.ofRows
private theorem box12112_31_gram733_right_eq : splitChild? row12112Orientation.signs box12112_31_gram732_left 0 0 2 3 (99576716078517) true = box12112_31_gram733_right := by decide +kernel

private def box12112_31_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram733_left.bind (run row12112Orientation.signs 10 0x6194918393629271643072836032403143212130))).map Grid.toRows)
private def box12112_31_gram734_run0 : Option (Grid 12) := box12112_31_gram734_run0Rows.map Grid.ofRows
private theorem box12112_31_gram734_run0_eq : (box12112_31_gram733_left.bind (run row12112Orientation.signs 10 0x6194918393629271643072836032403143212130)) = box12112_31_gram734_run0 := by decide +kernel

private theorem box12112_31_gram734_run : box12112_31_gram733_left.bind (run row12112Orientation.signs 10 0x6194918393629271643072836032403143212130) = box12112_31_gram734_run0 :=
  box12112_31_gram734_run0_eq

def box12112_31_gram734 : Tree 12 := .close 10 0x6194918393629271643072836032403143212130
private theorem box12112_31_gram734_checked : box12112_31_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram733_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram734_run (by decide +kernel)

private def box12112_31_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram733_right.bind (run row12112Orientation.signs 13 0x9164918381326430613260324031432143104210321040212130))).map Grid.toRows)
private def box12112_31_gram735_run0 : Option (Grid 12) := box12112_31_gram735_run0Rows.map Grid.ofRows
private theorem box12112_31_gram735_run0_eq : (box12112_31_gram733_right.bind (run row12112Orientation.signs 13 0x9164918381326430613260324031432143104210321040212130)) = box12112_31_gram735_run0 := by decide +kernel

private theorem box12112_31_gram735_run : box12112_31_gram733_right.bind (run row12112Orientation.signs 13 0x9164918381326430613260324031432143104210321040212130) = box12112_31_gram735_run0 :=
  box12112_31_gram735_run0_eq

def box12112_31_gram735 : Tree 12 := .close 13 0x9164918381326430613260324031432143104210321040212130
private theorem box12112_31_gram735_checked : box12112_31_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram733_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram735_run (by decide +kernel)

def box12112_31_gram733 : Tree 12 := .split 0 0x0 2 3 (99576716078517) box12112_31_gram734 box12112_31_gram735
private theorem box12112_31_gram733_checked : box12112_31_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram732_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram733_run box12112_31_gram733_left_eq box12112_31_gram733_right_eq box12112_31_gram734_checked box12112_31_gram735_checked

private def box12112_31_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram732_right.bind (run row12112Orientation.signs 14 0x43626432428184214321423084538132403143214021813042858032))).map Grid.toRows)
private def box12112_31_gram736_run0 : Option (Grid 12) := box12112_31_gram736_run0Rows.map Grid.ofRows
private theorem box12112_31_gram736_run0_eq : (box12112_31_gram732_right.bind (run row12112Orientation.signs 14 0x43626432428184214321423084538132403143214021813042858032)) = box12112_31_gram736_run0 := by decide +kernel

private theorem box12112_31_gram736_run : box12112_31_gram732_right.bind (run row12112Orientation.signs 14 0x43626432428184214321423084538132403143214021813042858032) = box12112_31_gram736_run0 :=
  box12112_31_gram736_run0_eq

def box12112_31_gram736 : Tree 12 := .close 14 0x43626432428184214321423084538132403143214021813042858032
private theorem box12112_31_gram736_checked : box12112_31_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram732_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram736_run (by decide +kernel)

def box12112_31_gram732 : Tree 12 := .split 0 0x0 2 8 (-86448839603444) box12112_31_gram733 box12112_31_gram736
private theorem box12112_31_gram732_checked : box12112_31_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram726_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram732_run box12112_31_gram732_left_eq box12112_31_gram732_right_eq box12112_31_gram733_checked box12112_31_gram736_checked

def box12112_31_gram726 : Tree 12 := .split 12 0x403143104031431040314310403143104031431040214285 3 6 (10533061496342) box12112_31_gram727 box12112_31_gram732
private theorem box12112_31_gram726_checked : box12112_31_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram724_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram726_run box12112_31_gram726_left_eq box12112_31_gram726_right_eq box12112_31_gram727_checked box12112_31_gram732_checked

def box12112_31_gram724 : Tree 12 := .split 5 0x93629271867372636130 2 8 (-97653386698534) box12112_31_gram725 box12112_31_gram726
private theorem box12112_31_gram724_checked : box12112_31_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram714_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram724_run box12112_31_gram724_left_eq box12112_31_gram724_right_eq box12112_31_gram725_checked box12112_31_gram726_checked

def box12112_31_gram714 : Tree 12 := .split 2 0x72838132 3 6 (-1170501519546) box12112_31_gram715 box12112_31_gram724
private theorem box12112_31_gram714_checked : box12112_31_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram713_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram714_run box12112_31_gram714_left_eq box12112_31_gram714_right_eq box12112_31_gram715_checked box12112_31_gram724_checked

private def box12112_31_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram713_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_31_gram737_run0 : Option (Grid 12) := box12112_31_gram737_run0Rows.map Grid.ofRows
private theorem box12112_31_gram737_run0_eq : (box12112_31_gram713_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_31_gram737_run0 := by decide +kernel

private theorem box12112_31_gram737_run : box12112_31_gram713_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_31_gram737_run0 :=
  box12112_31_gram737_run0_eq

def box12112_31_gram737 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_31_gram737_checked : box12112_31_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram713_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram737_run (by decide +kernel)

def box12112_31_gram713 : Tree 12 := .split 1 0x6032 2 8 (-75244292508353) box12112_31_gram714 box12112_31_gram737
private theorem box12112_31_gram713_checked : box12112_31_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram705_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram713_run box12112_31_gram713_left_eq box12112_31_gram713_right_eq box12112_31_gram714_checked box12112_31_gram737_checked

def box12112_31_gram705 : Tree 12 := .split 16 0x2130321021303210213032102130321021303210213042103210213032102130 3 6 (-24577627551323) box12112_31_gram706 box12112_31_gram713
theorem box12112_31_gram705_checked : box12112_31_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram413_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram705_run box12112_31_gram705_left_eq box12112_31_gram705_right_eq box12112_31_gram706_checked box12112_31_gram713_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
