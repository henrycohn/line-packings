module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

/-! # Gram checks for row 5674 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_9_gram43_run : box5674_9_gram19_right.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram19_right :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram19_right

private def box5674_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram19_right 0 0 3 9 (-157893239755260) false).map Grid.toRows)
private def box5674_9_gram43_left : Option (Grid 12) := box5674_9_gram43_leftRows.map Grid.ofRows
private theorem box5674_9_gram43_left_eq : splitChild? row5674Orientation.signs box5674_9_gram19_right 0 0 3 9 (-157893239755260) false = box5674_9_gram43_left := by decide +kernel

private def box5674_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram19_right 0 0 3 9 (-157893239755260) true).map Grid.toRows)
private def box5674_9_gram43_right : Option (Grid 12) := box5674_9_gram43_rightRows.map Grid.ofRows
private theorem box5674_9_gram43_right_eq : splitChild? row5674Orientation.signs box5674_9_gram19_right 0 0 3 9 (-157893239755260) true = box5674_9_gram43_right := by decide +kernel

private def box5674_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram43_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram44_run0 : Option (Grid 12) := box5674_9_gram44_run0Rows.map Grid.ofRows
private theorem box5674_9_gram44_run0_eq : (box5674_9_gram43_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram44_run0 := by decide +kernel

private theorem box5674_9_gram44_run : box5674_9_gram43_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram44_run0 :=
  box5674_9_gram44_run0_eq

def box5674_9_gram44 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram44_checked : box5674_9_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram44_run (by decide +kernel)

private def box5674_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram43_right.bind (run row5674Orientation.signs 4 0xb396b162b932b293))).map Grid.toRows)
private def box5674_9_gram45_run0 : Option (Grid 12) := box5674_9_gram45_run0Rows.map Grid.ofRows
private theorem box5674_9_gram45_run0_eq : (box5674_9_gram43_right.bind (run row5674Orientation.signs 4 0xb396b162b932b293)) = box5674_9_gram45_run0 := by decide +kernel

private theorem box5674_9_gram45_run : box5674_9_gram43_right.bind (run row5674Orientation.signs 4 0xb396b162b932b293) = box5674_9_gram45_run0 :=
  box5674_9_gram45_run0_eq

private def box5674_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram45_run0 0 0 7 9 (-138420428953119) false).map Grid.toRows)
private def box5674_9_gram45_left : Option (Grid 12) := box5674_9_gram45_leftRows.map Grid.ofRows
private theorem box5674_9_gram45_left_eq : splitChild? row5674Orientation.signs box5674_9_gram45_run0 0 0 7 9 (-138420428953119) false = box5674_9_gram45_left := by decide +kernel

private def box5674_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram45_run0 0 0 7 9 (-138420428953119) true).map Grid.toRows)
private def box5674_9_gram45_right : Option (Grid 12) := box5674_9_gram45_rightRows.map Grid.ofRows
private theorem box5674_9_gram45_right_eq : splitChild? row5674Orientation.signs box5674_9_gram45_run0 0 0 7 9 (-138420428953119) true = box5674_9_gram45_right := by decide +kernel

private def box5674_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram45_left.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_9_gram46_run0 : Option (Grid 12) := box5674_9_gram46_run0Rows.map Grid.ofRows
private theorem box5674_9_gram46_run0_eq : (box5674_9_gram45_left.bind (run row5674Orientation.signs 1 0xa397)) = box5674_9_gram46_run0 := by decide +kernel

private theorem box5674_9_gram46_run : box5674_9_gram45_left.bind (run row5674Orientation.signs 1 0xa397) = box5674_9_gram46_run0 :=
  box5674_9_gram46_run0_eq

private def box5674_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram46_run0 0 0 1 9 (86426770328325) false).map Grid.toRows)
private def box5674_9_gram46_left : Option (Grid 12) := box5674_9_gram46_leftRows.map Grid.ofRows
private theorem box5674_9_gram46_left_eq : splitChild? row5674Orientation.signs box5674_9_gram46_run0 0 0 1 9 (86426770328325) false = box5674_9_gram46_left := by decide +kernel

private def box5674_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram46_run0 0 0 1 9 (86426770328325) true).map Grid.toRows)
private def box5674_9_gram46_right : Option (Grid 12) := box5674_9_gram46_rightRows.map Grid.ofRows
private theorem box5674_9_gram46_right_eq : splitChild? row5674Orientation.signs box5674_9_gram46_run0 0 0 1 9 (86426770328325) true = box5674_9_gram46_right := by decide +kernel

private def box5674_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram46_left.bind (run row5674Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5674_9_gram47_run0 : Option (Grid 12) := box5674_9_gram47_run0Rows.map Grid.ofRows
private theorem box5674_9_gram47_run0_eq : (box5674_9_gram46_left.bind (run row5674Orientation.signs 1 0xa295)) = box5674_9_gram47_run0 := by decide +kernel

private theorem box5674_9_gram47_run : box5674_9_gram46_left.bind (run row5674Orientation.signs 1 0xa295) = box5674_9_gram47_run0 :=
  box5674_9_gram47_run0_eq

private def box5674_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram47_run0 0 0 3 9 (-143262084361923) false).map Grid.toRows)
private def box5674_9_gram47_left : Option (Grid 12) := box5674_9_gram47_leftRows.map Grid.ofRows
private theorem box5674_9_gram47_left_eq : splitChild? row5674Orientation.signs box5674_9_gram47_run0 0 0 3 9 (-143262084361923) false = box5674_9_gram47_left := by decide +kernel

private def box5674_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram47_run0 0 0 3 9 (-143262084361923) true).map Grid.toRows)
private def box5674_9_gram47_right : Option (Grid 12) := box5674_9_gram47_rightRows.map Grid.ofRows
private theorem box5674_9_gram47_right_eq : splitChild? row5674Orientation.signs box5674_9_gram47_run0 0 0 3 9 (-143262084361923) true = box5674_9_gram47_right := by decide +kernel

private def box5674_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram47_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram48_run0 : Option (Grid 12) := box5674_9_gram48_run0Rows.map Grid.ofRows
private theorem box5674_9_gram48_run0_eq : (box5674_9_gram47_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram48_run0 := by decide +kernel

private theorem box5674_9_gram48_run : box5674_9_gram47_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram48_run0 :=
  box5674_9_gram48_run0_eq

def box5674_9_gram48 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram48_checked : box5674_9_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram48_run (by decide +kernel)

private def box5674_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram47_right.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b9322130a397b3963296a2b3b2a3ba93b932))).map Grid.toRows)
private def box5674_9_gram49_run0 : Option (Grid 12) := box5674_9_gram49_run0Rows.map Grid.ofRows
private theorem box5674_9_gram49_run0_eq : (box5674_9_gram47_right.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b9322130a397b3963296a2b3b2a3ba93b932)) = box5674_9_gram49_run0 := by decide +kernel

private def box5674_9_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram49_run0.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_9_gram49_run8 : Option (Grid 12) := box5674_9_gram49_run8Rows.map Grid.ofRows
private theorem box5674_9_gram49_run8_eq : (box5674_9_gram49_run0.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b932)) = box5674_9_gram49_run8 := by decide +kernel

private def box5674_9_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram49_run8.bind (run row5674Orientation.signs 6 0x219692a5a2b3b2a3b3a2ba32))).map Grid.toRows)
private def box5674_9_gram49_run16 : Option (Grid 12) := box5674_9_gram49_run16Rows.map Grid.ofRows
private theorem box5674_9_gram49_run16_eq : (box5674_9_gram49_run8.bind (run row5674Orientation.signs 6 0x219692a5a2b3b2a3b3a2ba32)) = box5674_9_gram49_run16 := by decide +kernel

private theorem box5674_9_gram49_run : box5674_9_gram47_right.bind (run row5674Orientation.signs 22 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b9322130a397b3963296a2b3b2a3ba93b932) = box5674_9_gram49_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b9322130a397b3963296a2b3b2a3ba93b932 box5674_9_gram49_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b932 box5674_9_gram49_run8_eq (box5674_9_gram49_run16_eq))

def box5674_9_gram49 : Tree 12 := .close 22 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b9322130a397b3963296a2b3b2a3ba93b932
private theorem box5674_9_gram49_checked : box5674_9_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram49_run (by decide +kernel)

def box5674_9_gram47 : Tree 12 := .split 1 0xa295 3 9 (-143262084361923) box5674_9_gram48 box5674_9_gram49
private theorem box5674_9_gram47_checked : box5674_9_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram47_run box5674_9_gram47_left_eq box5674_9_gram47_right_eq box5674_9_gram48_checked box5674_9_gram49_checked

private def box5674_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram46_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram50_run0 : Option (Grid 12) := box5674_9_gram50_run0Rows.map Grid.ofRows
private theorem box5674_9_gram50_run0_eq : (box5674_9_gram46_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram50_run0 := by decide +kernel

private theorem box5674_9_gram50_run : box5674_9_gram46_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram50_run0 :=
  box5674_9_gram50_run0_eq

def box5674_9_gram50 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram50_checked : box5674_9_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram50_run (by decide +kernel)

def box5674_9_gram46 : Tree 12 := .split 1 0xa397 1 9 (86426770328325) box5674_9_gram47 box5674_9_gram50
private theorem box5674_9_gram46_checked : box5674_9_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram46_run box5674_9_gram46_left_eq box5674_9_gram46_right_eq box5674_9_gram47_checked box5674_9_gram50_checked

private def box5674_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram45_right.bind (run row5674Orientation.signs 6 0xa1b3a193a397827676937293))).map Grid.toRows)
private def box5674_9_gram51_run0 : Option (Grid 12) := box5674_9_gram51_run0Rows.map Grid.ofRows
private theorem box5674_9_gram51_run0_eq : (box5674_9_gram45_right.bind (run row5674Orientation.signs 6 0xa1b3a193a397827676937293)) = box5674_9_gram51_run0 := by decide +kernel

private theorem box5674_9_gram51_run : box5674_9_gram45_right.bind (run row5674Orientation.signs 6 0xa1b3a193a397827676937293) = box5674_9_gram51_run0 :=
  box5674_9_gram51_run0_eq

private def box5674_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram51_run0 0 0 1 9 (80625682768217) false).map Grid.toRows)
private def box5674_9_gram51_left : Option (Grid 12) := box5674_9_gram51_leftRows.map Grid.ofRows
private theorem box5674_9_gram51_left_eq : splitChild? row5674Orientation.signs box5674_9_gram51_run0 0 0 1 9 (80625682768217) false = box5674_9_gram51_left := by decide +kernel

private def box5674_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram51_run0 0 0 1 9 (80625682768217) true).map Grid.toRows)
private def box5674_9_gram51_right : Option (Grid 12) := box5674_9_gram51_rightRows.map Grid.ofRows
private theorem box5674_9_gram51_right_eq : splitChild? row5674Orientation.signs box5674_9_gram51_run0 0 0 1 9 (80625682768217) true = box5674_9_gram51_right := by decide +kernel

private def box5674_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram51_left.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a295804180434391a29140919031))).map Grid.toRows)
private def box5674_9_gram52_run0 : Option (Grid 12) := box5674_9_gram52_run0Rows.map Grid.ofRows
private theorem box5674_9_gram52_run0_eq : (box5674_9_gram51_left.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a295804180434391a29140919031)) = box5674_9_gram52_run0 := by decide +kernel

private def box5674_9_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram52_run0.bind (run row5674Orientation.signs 3 0xa29595a2a295))).map Grid.toRows)
private def box5674_9_gram52_run8 : Option (Grid 12) := box5674_9_gram52_run8Rows.map Grid.ofRows
private theorem box5674_9_gram52_run8_eq : (box5674_9_gram52_run0.bind (run row5674Orientation.signs 3 0xa29595a2a295)) = box5674_9_gram52_run8 := by decide +kernel

private theorem box5674_9_gram52_run : box5674_9_gram51_left.bind (run row5674Orientation.signs 11 0xa29595a2a29595a2a295804180434391a29140919031) = box5674_9_gram52_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0xa29595a2a29595a2a295804180434391a29140919031 box5674_9_gram52_run0_eq (box5674_9_gram52_run8_eq)

private def box5674_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram52_run8 0 0 3 9 (-143262084361923) false).map Grid.toRows)
private def box5674_9_gram52_left : Option (Grid 12) := box5674_9_gram52_leftRows.map Grid.ofRows
private theorem box5674_9_gram52_left_eq : splitChild? row5674Orientation.signs box5674_9_gram52_run8 0 0 3 9 (-143262084361923) false = box5674_9_gram52_left := by decide +kernel

private def box5674_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram52_run8 0 0 3 9 (-143262084361923) true).map Grid.toRows)
private def box5674_9_gram52_right : Option (Grid 12) := box5674_9_gram52_rightRows.map Grid.ofRows
private theorem box5674_9_gram52_right_eq : splitChild? row5674Orientation.signs box5674_9_gram52_run8 0 0 3 9 (-143262084361923) true = box5674_9_gram52_right := by decide +kernel

private def box5674_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram52_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram53_run0 : Option (Grid 12) := box5674_9_gram53_run0Rows.map Grid.ofRows
private theorem box5674_9_gram53_run0_eq : (box5674_9_gram52_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram53_run0 := by decide +kernel

private theorem box5674_9_gram53_run : box5674_9_gram52_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram53_run0 :=
  box5674_9_gram53_run0_eq

def box5674_9_gram53 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram53_checked : box5674_9_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram53_run (by decide +kernel)

private def box5674_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram52_right.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a2b162b062b932a291409198702130a397b3963296b293a1939063b932))).map Grid.toRows)
private def box5674_9_gram54_run0 : Option (Grid 12) := box5674_9_gram54_run0Rows.map Grid.ofRows
private theorem box5674_9_gram54_run0_eq : (box5674_9_gram52_right.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a2b162b062b932a291409198702130a397b3963296b293a1939063b932)) = box5674_9_gram54_run0 := by decide +kernel

private def box5674_9_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram54_run0.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a2b162b062b932a29140919870))).map Grid.toRows)
private def box5674_9_gram54_run8 : Option (Grid 12) := box5674_9_gram54_run8Rows.map Grid.ofRows
private theorem box5674_9_gram54_run8_eq : (box5674_9_gram54_run0.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a2b162b062b932a29140919870)) = box5674_9_gram54_run8 := by decide +kernel

private def box5674_9_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram54_run8.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93))).map Grid.toRows)
private def box5674_9_gram54_run16 : Option (Grid 12) := box5674_9_gram54_run16Rows.map Grid.ofRows
private theorem box5674_9_gram54_run16_eq : (box5674_9_gram54_run8.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93)) = box5674_9_gram54_run16 := by decide +kernel

private def box5674_9_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram54_run16.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041))).map Grid.toRows)
private def box5674_9_gram54_run24 : Option (Grid 12) := box5674_9_gram54_run24Rows.map Grid.ofRows
private theorem box5674_9_gram54_run24_eq : (box5674_9_gram54_run16.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041)) = box5674_9_gram54_run24 := by decide +kernel

private def box5674_9_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram54_run24.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a2))).map Grid.toRows)
private def box5674_9_gram54_run32 : Option (Grid 12) := box5674_9_gram54_run32Rows.map Grid.ofRows
private theorem box5674_9_gram54_run32_eq : (box5674_9_gram54_run24.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a2)) = box5674_9_gram54_run32 := by decide +kernel

private def box5674_9_gram54_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram54_run32.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870))).map Grid.toRows)
private def box5674_9_gram54_run40 : Option (Grid 12) := box5674_9_gram54_run40Rows.map Grid.ofRows
private theorem box5674_9_gram54_run40_eq : (box5674_9_gram54_run32.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870)) = box5674_9_gram54_run40 := by decide +kernel

private def box5674_9_gram54_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram54_run40.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3))).map Grid.toRows)
private def box5674_9_gram54_run48 : Option (Grid 12) := box5674_9_gram54_run48Rows.map Grid.ofRows
private theorem box5674_9_gram54_run48_eq : (box5674_9_gram54_run40.bind (run row5674Orientation.signs 8 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3)) = box5674_9_gram54_run48 := by decide +kernel

private def box5674_9_gram54_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram54_run48.bind (run row5674Orientation.signs 5 0xb491b961b941b921b430))).map Grid.toRows)
private def box5674_9_gram54_run56 : Option (Grid 12) := box5674_9_gram54_run56Rows.map Grid.ofRows
private theorem box5674_9_gram54_run56_eq : (box5674_9_gram54_run48.bind (run row5674Orientation.signs 5 0xb491b961b941b921b430)) = box5674_9_gram54_run56 := by decide +kernel

private theorem box5674_9_gram54_run : box5674_9_gram52_right.bind (run row5674Orientation.signs 61 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a2b162b062b932a291409198702130a397b3963296b293a1939063b932) = box5674_9_gram54_run56 :=
  run_from_eq row5674Orientation.signs 8 53 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a2b162b062b932a291409198702130a397b3963296b293a1939063b932 box5674_9_gram54_run0_eq (run_from_eq row5674Orientation.signs 8 45 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a2b162b062b932a29140919870 box5674_9_gram54_run8_eq (run_from_eq row5674Orientation.signs 8 37 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93 box5674_9_gram54_run16_eq (run_from_eq row5674Orientation.signs 8 29 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041 box5674_9_gram54_run24_eq (run_from_eq row5674Orientation.signs 8 21 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a2 box5674_9_gram54_run32_eq (run_from_eq row5674Orientation.signs 8 13 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870 box5674_9_gram54_run40_eq (run_from_eq row5674Orientation.signs 8 5 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3 box5674_9_gram54_run48_eq (box5674_9_gram54_run56_eq)))))))

def box5674_9_gram54 : Tree 12 := .close 61 0xb491b961b941b921b430b230b13021303297b39672a5b18440b3b0438192b062b9328291b03175909870b43021303210b396b184b2a3ba9395a28192b0625062b9326032a29182918041b43021303210b396a295a1b3b2a3ba93a19395a2b162b062b932a291409198702130a397b3963296b293a1939063b932
private theorem box5674_9_gram54_checked : box5674_9_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram54_run (by decide +kernel)

def box5674_9_gram52 : Tree 12 := .split 11 0xa29595a2a29595a2a295804180434391a29140919031 3 9 (-143262084361923) box5674_9_gram53 box5674_9_gram54
private theorem box5674_9_gram52_checked : box5674_9_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram52_run box5674_9_gram52_left_eq box5674_9_gram52_right_eq box5674_9_gram53_checked box5674_9_gram54_checked

private def box5674_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram51_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram55_run0 : Option (Grid 12) := box5674_9_gram55_run0Rows.map Grid.ofRows
private theorem box5674_9_gram55_run0_eq : (box5674_9_gram51_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram55_run0 := by decide +kernel

private theorem box5674_9_gram55_run : box5674_9_gram51_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram55_run0 :=
  box5674_9_gram55_run0_eq

def box5674_9_gram55 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram55_checked : box5674_9_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram55_run (by decide +kernel)

def box5674_9_gram51 : Tree 12 := .split 6 0xa1b3a193a397827676937293 1 9 (80625682768217) box5674_9_gram52 box5674_9_gram55
private theorem box5674_9_gram51_checked : box5674_9_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram51_run box5674_9_gram51_left_eq box5674_9_gram51_right_eq box5674_9_gram52_checked box5674_9_gram55_checked

def box5674_9_gram45 : Tree 12 := .split 4 0xb396b162b932b293 7 9 (-138420428953119) box5674_9_gram46 box5674_9_gram51
private theorem box5674_9_gram45_checked : box5674_9_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram45_run box5674_9_gram45_left_eq box5674_9_gram45_right_eq box5674_9_gram46_checked box5674_9_gram51_checked

def box5674_9_gram43 : Tree 12 := .split 0 0x0 3 9 (-157893239755260) box5674_9_gram44 box5674_9_gram45
theorem box5674_9_gram43_checked : box5674_9_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram43_run box5674_9_gram43_left_eq box5674_9_gram43_right_eq box5674_9_gram44_checked box5674_9_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
