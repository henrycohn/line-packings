module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

/-! # Gram checks for row 5674 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_10_gram41_run : box5674_10_gram19_right.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram19_right :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram19_right

private def box5674_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram19_right 0 0 3 9 (-157968853261097) false).map Grid.toRows)
private def box5674_10_gram41_left : Option (Grid 12) := box5674_10_gram41_leftRows.map Grid.ofRows
private theorem box5674_10_gram41_left_eq : splitChild? row5674Orientation.signs box5674_10_gram19_right 0 0 3 9 (-157968853261097) false = box5674_10_gram41_left := by decide +kernel

private def box5674_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram19_right 0 0 3 9 (-157968853261097) true).map Grid.toRows)
private def box5674_10_gram41_right : Option (Grid 12) := box5674_10_gram41_rightRows.map Grid.ofRows
private theorem box5674_10_gram41_right_eq : splitChild? row5674Orientation.signs box5674_10_gram19_right 0 0 3 9 (-157968853261097) true = box5674_10_gram41_right := by decide +kernel

private def box5674_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram41_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram42_run0 : Option (Grid 12) := box5674_10_gram42_run0Rows.map Grid.ofRows
private theorem box5674_10_gram42_run0_eq : (box5674_10_gram41_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram42_run0 := by decide +kernel

private theorem box5674_10_gram42_run : box5674_10_gram41_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram42_run0 :=
  box5674_10_gram42_run0_eq

def box5674_10_gram42 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram42_checked : box5674_10_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram42_run (by decide +kernel)

private def box5674_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram41_right.bind (run row5674Orientation.signs 2 0xb162b293))).map Grid.toRows)
private def box5674_10_gram43_run0 : Option (Grid 12) := box5674_10_gram43_run0Rows.map Grid.ofRows
private theorem box5674_10_gram43_run0_eq : (box5674_10_gram41_right.bind (run row5674Orientation.signs 2 0xb162b293)) = box5674_10_gram43_run0 := by decide +kernel

private theorem box5674_10_gram43_run : box5674_10_gram41_right.bind (run row5674Orientation.signs 2 0xb162b293) = box5674_10_gram43_run0 :=
  box5674_10_gram43_run0_eq

private def box5674_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram43_run0 0 0 7 9 (-139059443395828) false).map Grid.toRows)
private def box5674_10_gram43_left : Option (Grid 12) := box5674_10_gram43_leftRows.map Grid.ofRows
private theorem box5674_10_gram43_left_eq : splitChild? row5674Orientation.signs box5674_10_gram43_run0 0 0 7 9 (-139059443395828) false = box5674_10_gram43_left := by decide +kernel

private def box5674_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram43_run0 0 0 7 9 (-139059443395828) true).map Grid.toRows)
private def box5674_10_gram43_right : Option (Grid 12) := box5674_10_gram43_rightRows.map Grid.ofRows
private theorem box5674_10_gram43_right_eq : splitChild? row5674Orientation.signs box5674_10_gram43_run0 0 0 7 9 (-139059443395828) true = box5674_10_gram43_right := by decide +kernel

private def box5674_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram43_left.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_10_gram44_run0 : Option (Grid 12) := box5674_10_gram44_run0Rows.map Grid.ofRows
private theorem box5674_10_gram44_run0_eq : (box5674_10_gram43_left.bind (run row5674Orientation.signs 1 0xa397)) = box5674_10_gram44_run0 := by decide +kernel

private theorem box5674_10_gram44_run : box5674_10_gram43_left.bind (run row5674Orientation.signs 1 0xa397) = box5674_10_gram44_run0 :=
  box5674_10_gram44_run0_eq

private def box5674_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram44_run0 0 0 1 9 (86969934613550) false).map Grid.toRows)
private def box5674_10_gram44_left : Option (Grid 12) := box5674_10_gram44_leftRows.map Grid.ofRows
private theorem box5674_10_gram44_left_eq : splitChild? row5674Orientation.signs box5674_10_gram44_run0 0 0 1 9 (86969934613550) false = box5674_10_gram44_left := by decide +kernel

private def box5674_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram44_run0 0 0 1 9 (86969934613550) true).map Grid.toRows)
private def box5674_10_gram44_right : Option (Grid 12) := box5674_10_gram44_rightRows.map Grid.ofRows
private theorem box5674_10_gram44_right_eq : splitChild? row5674Orientation.signs box5674_10_gram44_run0 0 0 1 9 (86969934613550) true = box5674_10_gram44_right := by decide +kernel

private def box5674_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram44_left.bind (run row5674Orientation.signs 5 0xb2a3b396a295ba93b932))).map Grid.toRows)
private def box5674_10_gram45_run0 : Option (Grid 12) := box5674_10_gram45_run0Rows.map Grid.ofRows
private theorem box5674_10_gram45_run0_eq : (box5674_10_gram44_left.bind (run row5674Orientation.signs 5 0xb2a3b396a295ba93b932)) = box5674_10_gram45_run0 := by decide +kernel

private theorem box5674_10_gram45_run : box5674_10_gram44_left.bind (run row5674Orientation.signs 5 0xb2a3b396a295ba93b932) = box5674_10_gram45_run0 :=
  box5674_10_gram45_run0_eq

private def box5674_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram45_run0 0 0 3 9 (-143451702195871) false).map Grid.toRows)
private def box5674_10_gram45_left : Option (Grid 12) := box5674_10_gram45_leftRows.map Grid.ofRows
private theorem box5674_10_gram45_left_eq : splitChild? row5674Orientation.signs box5674_10_gram45_run0 0 0 3 9 (-143451702195871) false = box5674_10_gram45_left := by decide +kernel

private def box5674_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram45_run0 0 0 3 9 (-143451702195871) true).map Grid.toRows)
private def box5674_10_gram45_right : Option (Grid 12) := box5674_10_gram45_rightRows.map Grid.ofRows
private theorem box5674_10_gram45_right_eq : splitChild? row5674Orientation.signs box5674_10_gram45_run0 0 0 3 9 (-143451702195871) true = box5674_10_gram45_right := by decide +kernel

private def box5674_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram45_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram46_run0 : Option (Grid 12) := box5674_10_gram46_run0Rows.map Grid.ofRows
private theorem box5674_10_gram46_run0_eq : (box5674_10_gram45_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram46_run0 := by decide +kernel

private theorem box5674_10_gram46_run : box5674_10_gram45_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram46_run0 :=
  box5674_10_gram46_run0_eq

def box5674_10_gram46 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram46_checked : box5674_10_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram46_run (by decide +kernel)

private def box5674_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram45_right.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b9322130a397b3963296a2b3b2a3ba93b932))).map Grid.toRows)
private def box5674_10_gram47_run0 : Option (Grid 12) := box5674_10_gram47_run0Rows.map Grid.ofRows
private theorem box5674_10_gram47_run0_eq : (box5674_10_gram45_right.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b9322130a397b3963296a2b3b2a3ba93b932)) = box5674_10_gram47_run0 := by decide +kernel

private def box5674_10_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram47_run0.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_10_gram47_run8 : Option (Grid 12) := box5674_10_gram47_run8Rows.map Grid.ofRows
private theorem box5674_10_gram47_run8_eq : (box5674_10_gram47_run0.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b932)) = box5674_10_gram47_run8 := by decide +kernel

private def box5674_10_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram47_run8.bind (run row5674Orientation.signs 6 0x219692a5a2b3b2a3b3a2ba32))).map Grid.toRows)
private def box5674_10_gram47_run16 : Option (Grid 12) := box5674_10_gram47_run16Rows.map Grid.ofRows
private theorem box5674_10_gram47_run16_eq : (box5674_10_gram47_run8.bind (run row5674Orientation.signs 6 0x219692a5a2b3b2a3b3a2ba32)) = box5674_10_gram47_run16 := by decide +kernel

private theorem box5674_10_gram47_run : box5674_10_gram45_right.bind (run row5674Orientation.signs 22 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b9322130a397b3963296a2b3b2a3ba93b932) = box5674_10_gram47_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b9322130a397b3963296a2b3b2a3ba93b932 box5674_10_gram47_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b932 box5674_10_gram47_run8_eq (box5674_10_gram47_run16_eq))

def box5674_10_gram47 : Tree 12 := .close 22 0x219692a5a2b3b2a3b3a2ba3221303210a295a2b3b2a3ba9395a2b9322130a397b3963296a2b3b2a3ba93b932
private theorem box5674_10_gram47_checked : box5674_10_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram47_run (by decide +kernel)

def box5674_10_gram45 : Tree 12 := .split 5 0xb2a3b396a295ba93b932 3 9 (-143451702195871) box5674_10_gram46 box5674_10_gram47
private theorem box5674_10_gram45_checked : box5674_10_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram45_run box5674_10_gram45_left_eq box5674_10_gram45_right_eq box5674_10_gram46_checked box5674_10_gram47_checked

private def box5674_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram44_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram48_run0 : Option (Grid 12) := box5674_10_gram48_run0Rows.map Grid.ofRows
private theorem box5674_10_gram48_run0_eq : (box5674_10_gram44_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram48_run0 := by decide +kernel

private theorem box5674_10_gram48_run : box5674_10_gram44_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram48_run0 :=
  box5674_10_gram48_run0_eq

def box5674_10_gram48 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram48_checked : box5674_10_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram48_run (by decide +kernel)

def box5674_10_gram44 : Tree 12 := .split 1 0xa397 1 9 (86969934613550) box5674_10_gram45 box5674_10_gram48
private theorem box5674_10_gram44_checked : box5674_10_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram44_run box5674_10_gram44_left_eq box5674_10_gram44_right_eq box5674_10_gram45_checked box5674_10_gram48_checked

private def box5674_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram43_right.bind (run row5674Orientation.signs 6 0xa1b3a193a397827676937293))).map Grid.toRows)
private def box5674_10_gram49_run0 : Option (Grid 12) := box5674_10_gram49_run0Rows.map Grid.ofRows
private theorem box5674_10_gram49_run0_eq : (box5674_10_gram43_right.bind (run row5674Orientation.signs 6 0xa1b3a193a397827676937293)) = box5674_10_gram49_run0 := by decide +kernel

private theorem box5674_10_gram49_run : box5674_10_gram43_right.bind (run row5674Orientation.signs 6 0xa1b3a193a397827676937293) = box5674_10_gram49_run0 :=
  box5674_10_gram49_run0_eq

private def box5674_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram49_run0 0 0 1 9 (80707095833760) false).map Grid.toRows)
private def box5674_10_gram49_left : Option (Grid 12) := box5674_10_gram49_leftRows.map Grid.ofRows
private theorem box5674_10_gram49_left_eq : splitChild? row5674Orientation.signs box5674_10_gram49_run0 0 0 1 9 (80707095833760) false = box5674_10_gram49_left := by decide +kernel

private def box5674_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram49_run0 0 0 1 9 (80707095833760) true).map Grid.toRows)
private def box5674_10_gram49_right : Option (Grid 12) := box5674_10_gram49_rightRows.map Grid.ofRows
private theorem box5674_10_gram49_right_eq : splitChild? row5674Orientation.signs box5674_10_gram49_run0 0 0 1 9 (80707095833760) true = box5674_10_gram49_right := by decide +kernel

private def box5674_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram49_left.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a295804180434391a29140919031))).map Grid.toRows)
private def box5674_10_gram50_run0 : Option (Grid 12) := box5674_10_gram50_run0Rows.map Grid.ofRows
private theorem box5674_10_gram50_run0_eq : (box5674_10_gram49_left.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a295804180434391a29140919031)) = box5674_10_gram50_run0 := by decide +kernel

private def box5674_10_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram50_run0.bind (run row5674Orientation.signs 3 0xa29595a2a295))).map Grid.toRows)
private def box5674_10_gram50_run8 : Option (Grid 12) := box5674_10_gram50_run8Rows.map Grid.ofRows
private theorem box5674_10_gram50_run8_eq : (box5674_10_gram50_run0.bind (run row5674Orientation.signs 3 0xa29595a2a295)) = box5674_10_gram50_run8 := by decide +kernel

private theorem box5674_10_gram50_run : box5674_10_gram49_left.bind (run row5674Orientation.signs 11 0xa29595a2a29595a2a295804180434391a29140919031) = box5674_10_gram50_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0xa29595a2a29595a2a295804180434391a29140919031 box5674_10_gram50_run0_eq (box5674_10_gram50_run8_eq)

private def box5674_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram50_run8 0 0 3 9 (-143451702195871) false).map Grid.toRows)
private def box5674_10_gram50_left : Option (Grid 12) := box5674_10_gram50_leftRows.map Grid.ofRows
private theorem box5674_10_gram50_left_eq : splitChild? row5674Orientation.signs box5674_10_gram50_run8 0 0 3 9 (-143451702195871) false = box5674_10_gram50_left := by decide +kernel

private def box5674_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram50_run8 0 0 3 9 (-143451702195871) true).map Grid.toRows)
private def box5674_10_gram50_right : Option (Grid 12) := box5674_10_gram50_rightRows.map Grid.ofRows
private theorem box5674_10_gram50_right_eq : splitChild? row5674Orientation.signs box5674_10_gram50_run8 0 0 3 9 (-143451702195871) true = box5674_10_gram50_right := by decide +kernel

private def box5674_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram50_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram51_run0 : Option (Grid 12) := box5674_10_gram51_run0Rows.map Grid.ofRows
private theorem box5674_10_gram51_run0_eq : (box5674_10_gram50_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram51_run0 := by decide +kernel

private theorem box5674_10_gram51_run : box5674_10_gram50_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram51_run0 :=
  box5674_10_gram51_run0_eq

def box5674_10_gram51 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram51_checked : box5674_10_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram51_run (by decide +kernel)

private def box5674_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram50_right.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a29182918041b43021303210a295a1b3b2a3ba93a19395a2b162b062b932a291409198702130a397b3963296b293a1939063b932))).map Grid.toRows)
private def box5674_10_gram52_run0 : Option (Grid 12) := box5674_10_gram52_run0Rows.map Grid.ofRows
private theorem box5674_10_gram52_run0_eq : (box5674_10_gram50_right.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a29182918041b43021303210a295a1b3b2a3ba93a19395a2b162b062b932a291409198702130a397b3963296b293a1939063b932)) = box5674_10_gram52_run0 := by decide +kernel

private def box5674_10_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram52_run0.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a29182918041b43021303210a295a1b3b2a3ba93a19395a2b162b062b932a29140919870))).map Grid.toRows)
private def box5674_10_gram52_run8 : Option (Grid 12) := box5674_10_gram52_run8Rows.map Grid.ofRows
private theorem box5674_10_gram52_run8_eq : (box5674_10_gram52_run0.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a29182918041b43021303210a295a1b3b2a3ba93a19395a2b162b062b932a29140919870)) = box5674_10_gram52_run8 := by decide +kernel

private def box5674_10_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram52_run8.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a29182918041b43021303210a295a1b3b2a3ba93))).map Grid.toRows)
private def box5674_10_gram52_run16 : Option (Grid 12) := box5674_10_gram52_run16Rows.map Grid.ofRows
private theorem box5674_10_gram52_run16_eq : (box5674_10_gram52_run8.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a29182918041b43021303210a295a1b3b2a3ba93)) = box5674_10_gram52_run16 := by decide +kernel

private def box5674_10_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram52_run16.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a2918291))).map Grid.toRows)
private def box5674_10_gram52_run24 : Option (Grid 12) := box5674_10_gram52_run24Rows.map Grid.ofRows
private theorem box5674_10_gram52_run24_eq : (box5674_10_gram52_run16.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a2918291)) = box5674_10_gram52_run24 := by decide +kernel

private def box5674_10_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram52_run24.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a2))).map Grid.toRows)
private def box5674_10_gram52_run32 : Option (Grid 12) := box5674_10_gram52_run32Rows.map Grid.ofRows
private theorem box5674_10_gram52_run32_eq : (box5674_10_gram52_run24.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a2)) = box5674_10_gram52_run32 := by decide +kernel

private def box5674_10_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram52_run32.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b4302130))).map Grid.toRows)
private def box5674_10_gram52_run40 : Option (Grid 12) := box5674_10_gram52_run40Rows.map Grid.ofRows
private theorem box5674_10_gram52_run40_eq : (box5674_10_gram52_run32.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b4302130)) = box5674_10_gram52_run40 := by decide +kernel

private def box5674_10_gram52_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram52_run40.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a2))).map Grid.toRows)
private def box5674_10_gram52_run48 : Option (Grid 12) := box5674_10_gram52_run48Rows.map Grid.ofRows
private theorem box5674_10_gram52_run48_eq : (box5674_10_gram52_run40.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a2)) = box5674_10_gram52_run48 := by decide +kernel

private def box5674_10_gram52_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram52_run48.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5))).map Grid.toRows)
private def box5674_10_gram52_run56 : Option (Grid 12) := box5674_10_gram52_run56Rows.map Grid.ofRows
private theorem box5674_10_gram52_run56_eq : (box5674_10_gram52_run48.bind (run row5674Orientation.signs 8 0x973232b1b230b13021303297b39672a5)) = box5674_10_gram52_run56 := by decide +kernel

private theorem box5674_10_gram52_run : box5674_10_gram50_right.bind (run row5674Orientation.signs 64 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a29182918041b43021303210a295a1b3b2a3ba93a19395a2b162b062b932a291409198702130a397b3963296b293a1939063b932) = box5674_10_gram52_run56 :=
  run_from_eq row5674Orientation.signs 8 56 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a29182918041b43021303210a295a1b3b2a3ba93a19395a2b162b062b932a291409198702130a397b3963296b293a1939063b932 box5674_10_gram52_run0_eq (run_from_eq row5674Orientation.signs 8 48 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a29182918041b43021303210a295a1b3b2a3ba93a19395a2b162b062b932a29140919870 box5674_10_gram52_run8_eq (run_from_eq row5674Orientation.signs 8 40 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a29182918041b43021303210a295a1b3b2a3ba93 box5674_10_gram52_run16_eq (run_from_eq row5674Orientation.signs 8 32 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a2918291 box5674_10_gram52_run24_eq (run_from_eq row5674Orientation.signs 8 24 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a2 box5674_10_gram52_run32_eq (run_from_eq row5674Orientation.signs 8 16 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b4302130 box5674_10_gram52_run40_eq (run_from_eq row5674Orientation.signs 8 8 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a2 box5674_10_gram52_run48_eq (box5674_10_gram52_run56_eq)))))))

def box5674_10_gram52 : Tree 12 := .close 64 0x973232b1b230b13021303297b39672a5a295b184a2b3b2a3ba937293b04395a28192b9328291b03175909870b43021303210b396a295b184a2b3b2a3ba9395a28192b162b0625062b9326032a29182918041b43021303210a295a1b3b2a3ba93a19395a2b162b062b932a291409198702130a397b3963296b293a1939063b932
private theorem box5674_10_gram52_checked : box5674_10_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram52_run (by decide +kernel)

def box5674_10_gram50 : Tree 12 := .split 11 0xa29595a2a29595a2a295804180434391a29140919031 3 9 (-143451702195871) box5674_10_gram51 box5674_10_gram52
private theorem box5674_10_gram50_checked : box5674_10_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram50_run box5674_10_gram50_left_eq box5674_10_gram50_right_eq box5674_10_gram51_checked box5674_10_gram52_checked

private def box5674_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram49_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram53_run0 : Option (Grid 12) := box5674_10_gram53_run0Rows.map Grid.ofRows
private theorem box5674_10_gram53_run0_eq : (box5674_10_gram49_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram53_run0 := by decide +kernel

private theorem box5674_10_gram53_run : box5674_10_gram49_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram53_run0 :=
  box5674_10_gram53_run0_eq

def box5674_10_gram53 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram53_checked : box5674_10_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram53_run (by decide +kernel)

def box5674_10_gram49 : Tree 12 := .split 6 0xa1b3a193a397827676937293 1 9 (80707095833760) box5674_10_gram50 box5674_10_gram53
private theorem box5674_10_gram49_checked : box5674_10_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram49_run box5674_10_gram49_left_eq box5674_10_gram49_right_eq box5674_10_gram50_checked box5674_10_gram53_checked

def box5674_10_gram43 : Tree 12 := .split 2 0xb162b293 7 9 (-139059443395828) box5674_10_gram44 box5674_10_gram49
private theorem box5674_10_gram43_checked : box5674_10_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram43_run box5674_10_gram43_left_eq box5674_10_gram43_right_eq box5674_10_gram44_checked box5674_10_gram49_checked

def box5674_10_gram41 : Tree 12 := .split 0 0x0 3 9 (-157968853261097) box5674_10_gram42 box5674_10_gram43
theorem box5674_10_gram41_checked : box5674_10_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram41_run box5674_10_gram41_left_eq box5674_10_gram41_right_eq box5674_10_gram42_checked box5674_10_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
