module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box09.Bounds

/-! # Gram checks for row 26365 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_9_gram40_run : box26365_9_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram2_right

private def box26365_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram2_right 0 0 2 4 (-142169309968577) false).map Grid.toRows)
private def box26365_9_gram40_left : Option (Grid 12) := box26365_9_gram40_leftRows.map Grid.ofRows
private theorem box26365_9_gram40_left_eq : splitChild? row26365Orientation.signs box26365_9_gram2_right 0 0 2 4 (-142169309968577) false = box26365_9_gram40_left := by decide +kernel

private def box26365_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram2_right 0 0 2 4 (-142169309968577) true).map Grid.toRows)
private def box26365_9_gram40_right : Option (Grid 12) := box26365_9_gram40_rightRows.map Grid.ofRows
private theorem box26365_9_gram40_right_eq : splitChild? row26365Orientation.signs box26365_9_gram2_right 0 0 2 4 (-142169309968577) true = box26365_9_gram40_right := by decide +kernel

private def box26365_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram40_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_9_gram41_run0 : Option (Grid 12) := box26365_9_gram41_run0Rows.map Grid.ofRows
private theorem box26365_9_gram41_run0_eq : (box26365_9_gram40_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_9_gram41_run0 := by decide +kernel

private theorem box26365_9_gram41_run : box26365_9_gram40_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_9_gram41_run0 :=
  box26365_9_gram41_run0_eq

def box26365_9_gram41 : Tree 12 := .close 1 0x4120
private theorem box26365_9_gram41_checked : box26365_9_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram41_run (by decide +kernel)

private def box26365_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram40_right.bind (run row26365Orientation.signs 1 0xa165))).map Grid.toRows)
private def box26365_9_gram42_run0 : Option (Grid 12) := box26365_9_gram42_run0Rows.map Grid.ofRows
private theorem box26365_9_gram42_run0_eq : (box26365_9_gram40_right.bind (run row26365Orientation.signs 1 0xa165)) = box26365_9_gram42_run0 := by decide +kernel

private theorem box26365_9_gram42_run : box26365_9_gram40_right.bind (run row26365Orientation.signs 1 0xa165) = box26365_9_gram42_run0 :=
  box26365_9_gram42_run0_eq

private def box26365_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram42_run0 0 0 2 9 (-138420428953119) false).map Grid.toRows)
private def box26365_9_gram42_left : Option (Grid 12) := box26365_9_gram42_leftRows.map Grid.ofRows
private theorem box26365_9_gram42_left_eq : splitChild? row26365Orientation.signs box26365_9_gram42_run0 0 0 2 9 (-138420428953119) false = box26365_9_gram42_left := by decide +kernel

private def box26365_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram42_run0 0 0 2 9 (-138420428953119) true).map Grid.toRows)
private def box26365_9_gram42_right : Option (Grid 12) := box26365_9_gram42_rightRows.map Grid.ofRows
private theorem box26365_9_gram42_right_eq : splitChild? row26365Orientation.signs box26365_9_gram42_run0 0 0 2 9 (-138420428953119) true = box26365_9_gram42_right := by decide +kernel

private def box26365_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram42_left.bind (run row26365Orientation.signs 1 0xa297))).map Grid.toRows)
private def box26365_9_gram43_run0 : Option (Grid 12) := box26365_9_gram43_run0Rows.map Grid.ofRows
private theorem box26365_9_gram43_run0_eq : (box26365_9_gram42_left.bind (run row26365Orientation.signs 1 0xa297)) = box26365_9_gram43_run0 := by decide +kernel

private theorem box26365_9_gram43_run : box26365_9_gram42_left.bind (run row26365Orientation.signs 1 0xa297) = box26365_9_gram43_run0 :=
  box26365_9_gram43_run0_eq

private def box26365_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram43_run0 0 0 2 4 (-125357851518875) false).map Grid.toRows)
private def box26365_9_gram43_left : Option (Grid 12) := box26365_9_gram43_leftRows.map Grid.ofRows
private theorem box26365_9_gram43_left_eq : splitChild? row26365Orientation.signs box26365_9_gram43_run0 0 0 2 4 (-125357851518875) false = box26365_9_gram43_left := by decide +kernel

private def box26365_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram43_run0 0 0 2 4 (-125357851518875) true).map Grid.toRows)
private def box26365_9_gram43_right : Option (Grid 12) := box26365_9_gram43_rightRows.map Grid.ofRows
private theorem box26365_9_gram43_right_eq : splitChild? row26365Orientation.signs box26365_9_gram43_run0 0 0 2 4 (-125357851518875) true = box26365_9_gram43_right := by decide +kernel

private def box26365_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram43_left.bind (run row26365Orientation.signs 32 0xa953a251a3215321a297a386a1865293a953a821a3215321a297a386a1655293704265a1a951a2519041a821532163409140a1866394529374929642904260429132a261a82132402140))).map Grid.toRows)
private def box26365_9_gram44_run0 : Option (Grid 12) := box26365_9_gram44_run0Rows.map Grid.ofRows
private theorem box26365_9_gram44_run0_eq : (box26365_9_gram43_left.bind (run row26365Orientation.signs 32 0xa953a251a3215321a297a386a1865293a953a821a3215321a297a386a1655293704265a1a951a2519041a821532163409140a1866394529374929642904260429132a261a82132402140)) = box26365_9_gram44_run0 := by decide +kernel

private def box26365_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram44_run0.bind (run row26365Orientation.signs 5 0xa953a251a3215321a297))).map Grid.toRows)
private def box26365_9_gram44_run32 : Option (Grid 12) := box26365_9_gram44_run32Rows.map Grid.ofRows
private theorem box26365_9_gram44_run32_eq : (box26365_9_gram44_run0.bind (run row26365Orientation.signs 5 0xa953a251a3215321a297)) = box26365_9_gram44_run32 := by decide +kernel

private theorem box26365_9_gram44_run : box26365_9_gram43_left.bind (run row26365Orientation.signs 37 0xa953a251a3215321a297a386a1865293a953a821a3215321a297a386a1655293704265a1a951a2519041a821532163409140a1866394529374929642904260429132a261a82132402140) = box26365_9_gram44_run32 :=
  run_from_eq row26365Orientation.signs 32 5 0xa953a251a3215321a297a386a1865293a953a821a3215321a297a386a1655293704265a1a951a2519041a821532163409140a1866394529374929642904260429132a261a82132402140 box26365_9_gram44_run0_eq (box26365_9_gram44_run32_eq)

private def box26365_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram44_run32 0 0 2 9 (-149930731162240) false).map Grid.toRows)
private def box26365_9_gram44_left : Option (Grid 12) := box26365_9_gram44_leftRows.map Grid.ofRows
private theorem box26365_9_gram44_left_eq : splitChild? row26365Orientation.signs box26365_9_gram44_run32 0 0 2 9 (-149930731162240) false = box26365_9_gram44_left := by decide +kernel

private def box26365_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram44_run32 0 0 2 9 (-149930731162240) true).map Grid.toRows)
private def box26365_9_gram44_right : Option (Grid 12) := box26365_9_gram44_rightRows.map Grid.ofRows
private theorem box26365_9_gram44_right_eq : splitChild? row26365Orientation.signs box26365_9_gram44_run32 0 0 2 9 (-149930731162240) true = box26365_9_gram44_right := by decide +kernel

private def box26365_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram44_left.bind (run row26365Orientation.signs 8 0xa297a742a25152935321914052939072))).map Grid.toRows)
private def box26365_9_gram45_run0 : Option (Grid 12) := box26365_9_gram45_run0Rows.map Grid.ofRows
private theorem box26365_9_gram45_run0_eq : (box26365_9_gram44_left.bind (run row26365Orientation.signs 8 0xa297a742a25152935321914052939072)) = box26365_9_gram45_run0 := by decide +kernel

private theorem box26365_9_gram45_run : box26365_9_gram44_left.bind (run row26365Orientation.signs 8 0xa297a742a25152935321914052939072) = box26365_9_gram45_run0 :=
  box26365_9_gram45_run0_eq

private def box26365_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram45_run0 0 0 2 4 (-133763580743726) false).map Grid.toRows)
private def box26365_9_gram45_left : Option (Grid 12) := box26365_9_gram45_leftRows.map Grid.ofRows
private theorem box26365_9_gram45_left_eq : splitChild? row26365Orientation.signs box26365_9_gram45_run0 0 0 2 4 (-133763580743726) false = box26365_9_gram45_left := by decide +kernel

private def box26365_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram45_run0 0 0 2 4 (-133763580743726) true).map Grid.toRows)
private def box26365_9_gram45_right : Option (Grid 12) := box26365_9_gram45_rightRows.map Grid.ofRows
private theorem box26365_9_gram45_right_eq : splitChild? row26365Orientation.signs box26365_9_gram45_run0 0 0 2 4 (-133763580743726) true = box26365_9_gram45_right := by decide +kernel

private def box26365_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram45_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_9_gram46_run0 : Option (Grid 12) := box26365_9_gram46_run0Rows.map Grid.ofRows
private theorem box26365_9_gram46_run0_eq : (box26365_9_gram45_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_9_gram46_run0 := by decide +kernel

private theorem box26365_9_gram46_run : box26365_9_gram45_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_9_gram46_run0 :=
  box26365_9_gram46_run0_eq

def box26365_9_gram46 : Tree 12 := .close 1 0x4120
private theorem box26365_9_gram46_checked : box26365_9_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram46_run (by decide +kernel)

private def box26365_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram45_right.bind (run row26365Orientation.signs 25 0x91a6a18691a5a1956194a962a951a2519140a297a18691a5a1956194a962a742a2519041a297a18691a56194a962a7429642))).map Grid.toRows)
private def box26365_9_gram47_run0 : Option (Grid 12) := box26365_9_gram47_run0Rows.map Grid.ofRows
private theorem box26365_9_gram47_run0_eq : (box26365_9_gram45_right.bind (run row26365Orientation.signs 25 0x91a6a18691a5a1956194a962a951a2519140a297a18691a5a1956194a962a742a2519041a297a18691a56194a962a7429642)) = box26365_9_gram47_run0 := by decide +kernel

private theorem box26365_9_gram47_run : box26365_9_gram45_right.bind (run row26365Orientation.signs 25 0x91a6a18691a5a1956194a962a951a2519140a297a18691a5a1956194a962a742a2519041a297a18691a56194a962a7429642) = box26365_9_gram47_run0 :=
  box26365_9_gram47_run0_eq

def box26365_9_gram47 : Tree 12 := .close 25 0x91a6a18691a5a1956194a962a951a2519140a297a18691a5a1956194a962a742a2519041a297a18691a56194a962a7429642
private theorem box26365_9_gram47_checked : box26365_9_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram47_run (by decide +kernel)

def box26365_9_gram45 : Tree 12 := .split 8 0xa297a742a25152935321914052939072 2 4 (-133763580743726) box26365_9_gram46 box26365_9_gram47
private theorem box26365_9_gram45_checked : box26365_9_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram45_run box26365_9_gram45_left_eq box26365_9_gram45_right_eq box26365_9_gram46_checked box26365_9_gram47_checked

private def box26365_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram44_right.bind (run row26365Orientation.signs 26 0xa186a1956194a96296a1a281a861a261a951a821914082a681a691a5a195a962a2519041a8219140a29791a552939072a9629642))).map Grid.toRows)
private def box26365_9_gram48_run0 : Option (Grid 12) := box26365_9_gram48_run0Rows.map Grid.ofRows
private theorem box26365_9_gram48_run0_eq : (box26365_9_gram44_right.bind (run row26365Orientation.signs 26 0xa186a1956194a96296a1a281a861a261a951a821914082a681a691a5a195a962a2519041a8219140a29791a552939072a9629642)) = box26365_9_gram48_run0 := by decide +kernel

private theorem box26365_9_gram48_run : box26365_9_gram44_right.bind (run row26365Orientation.signs 26 0xa186a1956194a96296a1a281a861a261a951a821914082a681a691a5a195a962a2519041a8219140a29791a552939072a9629642) = box26365_9_gram48_run0 :=
  box26365_9_gram48_run0_eq

def box26365_9_gram48 : Tree 12 := .close 26 0xa186a1956194a96296a1a281a861a261a951a821914082a681a691a5a195a962a2519041a8219140a29791a552939072a9629642
private theorem box26365_9_gram48_checked : box26365_9_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram48_run (by decide +kernel)

def box26365_9_gram44 : Tree 12 := .split 37 0xa953a251a3215321a297a386a1865293a953a821a3215321a297a386a1655293704265a1a951a2519041a821532163409140a1866394529374929642904260429132a261a82132402140 2 9 (-149930731162240) box26365_9_gram45 box26365_9_gram48
private theorem box26365_9_gram44_checked : box26365_9_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram44_run box26365_9_gram44_left_eq box26365_9_gram44_right_eq box26365_9_gram45_checked box26365_9_gram48_checked

private theorem box26365_9_gram49_run : box26365_9_gram43_right.bind (run row26365Orientation.signs 0 0x0) = box26365_9_gram43_right :=
  run_from_zero row26365Orientation.signs 0 box26365_9_gram43_right

private def box26365_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram43_right 0 0 2 9 (-149930731162240) false).map Grid.toRows)
private def box26365_9_gram49_left : Option (Grid 12) := box26365_9_gram49_leftRows.map Grid.ofRows
private theorem box26365_9_gram49_left_eq : splitChild? row26365Orientation.signs box26365_9_gram43_right 0 0 2 9 (-149930731162240) false = box26365_9_gram49_left := by decide +kernel

private def box26365_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram43_right 0 0 2 9 (-149930731162240) true).map Grid.toRows)
private def box26365_9_gram49_right : Option (Grid 12) := box26365_9_gram49_rightRows.map Grid.ofRows
private theorem box26365_9_gram49_right_eq : splitChild? row26365Orientation.signs box26365_9_gram43_right 0 0 2 9 (-149930731162240) true = box26365_9_gram49_right := by decide +kernel

private def box26365_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram49_left.bind (run row26365Orientation.signs 8 0x9041a82191409130a297907270427492))).map Grid.toRows)
private def box26365_9_gram50_run0 : Option (Grid 12) := box26365_9_gram50_run0Rows.map Grid.ofRows
private theorem box26365_9_gram50_run0_eq : (box26365_9_gram49_left.bind (run row26365Orientation.signs 8 0x9041a82191409130a297907270427492)) = box26365_9_gram50_run0 := by decide +kernel

private theorem box26365_9_gram50_run : box26365_9_gram49_left.bind (run row26365Orientation.signs 8 0x9041a82191409130a297907270427492) = box26365_9_gram50_run0 :=
  box26365_9_gram50_run0_eq

private def box26365_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram50_run0 0 0 2 4 (-116952122294024) false).map Grid.toRows)
private def box26365_9_gram50_left : Option (Grid 12) := box26365_9_gram50_leftRows.map Grid.ofRows
private theorem box26365_9_gram50_left_eq : splitChild? row26365Orientation.signs box26365_9_gram50_run0 0 0 2 4 (-116952122294024) false = box26365_9_gram50_left := by decide +kernel

private def box26365_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram50_run0 0 0 2 4 (-116952122294024) true).map Grid.toRows)
private def box26365_9_gram50_right : Option (Grid 12) := box26365_9_gram50_rightRows.map Grid.ofRows
private theorem box26365_9_gram50_right_eq : splitChild? row26365Orientation.signs box26365_9_gram50_run0 0 0 2 4 (-116952122294024) true = box26365_9_gram50_right := by decide +kernel

private def box26365_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram50_left.bind (run row26365Orientation.signs 18 0x5321a1655293a74265a1a2515321a1866194219452939140907296427042a82132402140))).map Grid.toRows)
private def box26365_9_gram51_run0 : Option (Grid 12) := box26365_9_gram51_run0Rows.map Grid.ofRows
private theorem box26365_9_gram51_run0_eq : (box26365_9_gram50_left.bind (run row26365Orientation.signs 18 0x5321a1655293a74265a1a2515321a1866194219452939140907296427042a82132402140)) = box26365_9_gram51_run0 := by decide +kernel

private theorem box26365_9_gram51_run : box26365_9_gram50_left.bind (run row26365Orientation.signs 18 0x5321a1655293a74265a1a2515321a1866194219452939140907296427042a82132402140) = box26365_9_gram51_run0 :=
  box26365_9_gram51_run0_eq

private def box26365_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram51_run0 0 0 2 9 (-155685882266800) false).map Grid.toRows)
private def box26365_9_gram51_left : Option (Grid 12) := box26365_9_gram51_leftRows.map Grid.ofRows
private theorem box26365_9_gram51_left_eq : splitChild? row26365Orientation.signs box26365_9_gram51_run0 0 0 2 9 (-155685882266800) false = box26365_9_gram51_left := by decide +kernel

private def box26365_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram51_run0 0 0 2 9 (-155685882266800) true).map Grid.toRows)
private def box26365_9_gram51_right : Option (Grid 12) := box26365_9_gram51_rightRows.map Grid.ofRows
private theorem box26365_9_gram51_right_eq : splitChild? row26365Orientation.signs box26365_9_gram51_run0 0 0 2 9 (-155685882266800) true = box26365_9_gram51_right := by decide +kernel

private def box26365_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram51_left.bind (run row26365Orientation.signs 12 0x61a56593532193406340a186619421946094904290729642))).map Grid.toRows)
private def box26365_9_gram52_run0 : Option (Grid 12) := box26365_9_gram52_run0Rows.map Grid.ofRows
private theorem box26365_9_gram52_run0_eq : (box26365_9_gram51_left.bind (run row26365Orientation.signs 12 0x61a56593532193406340a186619421946094904290729642)) = box26365_9_gram52_run0 := by decide +kernel

private theorem box26365_9_gram52_run : box26365_9_gram51_left.bind (run row26365Orientation.signs 12 0x61a56593532193406340a186619421946094904290729642) = box26365_9_gram52_run0 :=
  box26365_9_gram52_run0_eq

def box26365_9_gram52 : Tree 12 := .close 12 0x61a56593532193406340a186619421946094904290729642
private theorem box26365_9_gram52_checked : box26365_9_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram52_run (by decide +kernel)

private def box26365_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram51_right.bind (run row26365Orientation.signs 20 0x61a5659454a15491a18691a5a1956194a962a2519140a297a18661942194529390729642a951a821))).map Grid.toRows)
private def box26365_9_gram53_run0 : Option (Grid 12) := box26365_9_gram53_run0Rows.map Grid.ofRows
private theorem box26365_9_gram53_run0_eq : (box26365_9_gram51_right.bind (run row26365Orientation.signs 20 0x61a5659454a15491a18691a5a1956194a962a2519140a297a18661942194529390729642a951a821)) = box26365_9_gram53_run0 := by decide +kernel

private theorem box26365_9_gram53_run : box26365_9_gram51_right.bind (run row26365Orientation.signs 20 0x61a5659454a15491a18691a5a1956194a962a2519140a297a18661942194529390729642a951a821) = box26365_9_gram53_run0 :=
  box26365_9_gram53_run0_eq

def box26365_9_gram53 : Tree 12 := .close 20 0x61a5659454a15491a18691a5a1956194a962a2519140a297a18661942194529390729642a951a821
private theorem box26365_9_gram53_checked : box26365_9_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram53_run (by decide +kernel)

def box26365_9_gram51 : Tree 12 := .split 18 0x5321a1655293a74265a1a2515321a1866194219452939140907296427042a82132402140 2 9 (-155685882266800) box26365_9_gram52 box26365_9_gram53
private theorem box26365_9_gram51_checked : box26365_9_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram51_run box26365_9_gram51_left_eq box26365_9_gram51_right_eq box26365_9_gram52_checked box26365_9_gram53_checked

private def box26365_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram50_right.bind (run row26365Orientation.signs 12 0x61a565935391934063409140a18663946194609496429042))).map Grid.toRows)
private def box26365_9_gram54_run0 : Option (Grid 12) := box26365_9_gram54_run0Rows.map Grid.ofRows
private theorem box26365_9_gram54_run0_eq : (box26365_9_gram50_right.bind (run row26365Orientation.signs 12 0x61a565935391934063409140a18663946194609496429042)) = box26365_9_gram54_run0 := by decide +kernel

private theorem box26365_9_gram54_run : box26365_9_gram50_right.bind (run row26365Orientation.signs 12 0x61a565935391934063409140a18663946194609496429042) = box26365_9_gram54_run0 :=
  box26365_9_gram54_run0_eq

def box26365_9_gram54 : Tree 12 := .close 12 0x61a565935391934063409140a18663946194609496429042
private theorem box26365_9_gram54_checked : box26365_9_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram54_run (by decide +kernel)

def box26365_9_gram50 : Tree 12 := .split 8 0x9041a82191409130a297907270427492 2 4 (-116952122294024) box26365_9_gram51 box26365_9_gram54
private theorem box26365_9_gram50_checked : box26365_9_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram50_run box26365_9_gram50_left_eq box26365_9_gram50_right_eq box26365_9_gram51_checked box26365_9_gram54_checked

private def box26365_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram49_right.bind (run row26365Orientation.signs 30 0xa297a186a951a821a297a16565a1a261a951a186a821a297a16565a1a261a951a1869041a82191409130a1659072704265a1a261a18652937492a821))).map Grid.toRows)
private def box26365_9_gram55_run0 : Option (Grid 12) := box26365_9_gram55_run0Rows.map Grid.ofRows
private theorem box26365_9_gram55_run0_eq : (box26365_9_gram49_right.bind (run row26365Orientation.signs 30 0xa297a186a951a821a297a16565a1a261a951a186a821a297a16565a1a261a951a1869041a82191409130a1659072704265a1a261a18652937492a821)) = box26365_9_gram55_run0 := by decide +kernel

private theorem box26365_9_gram55_run : box26365_9_gram49_right.bind (run row26365Orientation.signs 30 0xa297a186a951a821a297a16565a1a261a951a186a821a297a16565a1a261a951a1869041a82191409130a1659072704265a1a261a18652937492a821) = box26365_9_gram55_run0 :=
  box26365_9_gram55_run0_eq

private def box26365_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram55_run0 0 0 2 4 (-116952122294024) false).map Grid.toRows)
private def box26365_9_gram55_left : Option (Grid 12) := box26365_9_gram55_leftRows.map Grid.ofRows
private theorem box26365_9_gram55_left_eq : splitChild? row26365Orientation.signs box26365_9_gram55_run0 0 0 2 4 (-116952122294024) false = box26365_9_gram55_left := by decide +kernel

private def box26365_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram55_run0 0 0 2 4 (-116952122294024) true).map Grid.toRows)
private def box26365_9_gram55_right : Option (Grid 12) := box26365_9_gram55_rightRows.map Grid.ofRows
private theorem box26365_9_gram55_right_eq : splitChild? row26365Orientation.signs box26365_9_gram55_run0 0 0 2 4 (-116952122294024) true = box26365_9_gram55_right := by decide +kernel

private def box26365_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram55_left.bind (run row26365Orientation.signs 32 0xa195a9629642a25192409140a1866194219490429041a82191a5a962a251a297a1866194a951a8219140a297a186a16561942194529390729642704265a1a951a251a82132402140))).map Grid.toRows)
private def box26365_9_gram56_run0 : Option (Grid 12) := box26365_9_gram56_run0Rows.map Grid.ofRows
private theorem box26365_9_gram56_run0_eq : (box26365_9_gram55_left.bind (run row26365Orientation.signs 32 0xa195a9629642a25192409140a1866194219490429041a82191a5a962a251a297a1866194a951a8219140a297a186a16561942194529390729642704265a1a951a251a82132402140)) = box26365_9_gram56_run0 := by decide +kernel

private def box26365_9_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram56_run0.bind (run row26365Orientation.signs 4 0xa195a9629642a251))).map Grid.toRows)
private def box26365_9_gram56_run32 : Option (Grid 12) := box26365_9_gram56_run32Rows.map Grid.ofRows
private theorem box26365_9_gram56_run32_eq : (box26365_9_gram56_run0.bind (run row26365Orientation.signs 4 0xa195a9629642a251)) = box26365_9_gram56_run32 := by decide +kernel

private theorem box26365_9_gram56_run : box26365_9_gram55_left.bind (run row26365Orientation.signs 36 0xa195a9629642a25192409140a1866194219490429041a82191a5a962a251a297a1866194a951a8219140a297a186a16561942194529390729642704265a1a951a251a82132402140) = box26365_9_gram56_run32 :=
  run_from_eq row26365Orientation.signs 32 4 0xa195a9629642a25192409140a1866194219490429041a82191a5a962a251a297a1866194a951a8219140a297a186a16561942194529390729642704265a1a951a251a82132402140 box26365_9_gram56_run0_eq (box26365_9_gram56_run32_eq)

def box26365_9_gram56 : Tree 12 := .close 36 0xa195a9629642a25192409140a1866194219490429041a82191a5a962a251a297a1866194a951a8219140a297a186a16561942194529390729642704265a1a951a251a82132402140
private theorem box26365_9_gram56_checked : box26365_9_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram56_run (by decide +kernel)

private def box26365_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram55_right.bind (run row26365Orientation.signs 4 0x9420907270427492))).map Grid.toRows)
private def box26365_9_gram57_run0 : Option (Grid 12) := box26365_9_gram57_run0Rows.map Grid.ofRows
private theorem box26365_9_gram57_run0_eq : (box26365_9_gram55_right.bind (run row26365Orientation.signs 4 0x9420907270427492)) = box26365_9_gram57_run0 := by decide +kernel

private theorem box26365_9_gram57_run : box26365_9_gram55_right.bind (run row26365Orientation.signs 4 0x9420907270427492) = box26365_9_gram57_run0 :=
  box26365_9_gram57_run0_eq

def box26365_9_gram57 : Tree 12 := .close 4 0x9420907270427492
private theorem box26365_9_gram57_checked : box26365_9_gram57.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram57_run (by decide +kernel)

def box26365_9_gram55 : Tree 12 := .split 30 0xa297a186a951a821a297a16565a1a261a951a186a821a297a16565a1a261a951a1869041a82191409130a1659072704265a1a261a18652937492a821 2 4 (-116952122294024) box26365_9_gram56 box26365_9_gram57
private theorem box26365_9_gram55_checked : box26365_9_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram49_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram55_run box26365_9_gram55_left_eq box26365_9_gram55_right_eq box26365_9_gram56_checked box26365_9_gram57_checked

def box26365_9_gram49 : Tree 12 := .split 0 0x0 2 9 (-149930731162240) box26365_9_gram50 box26365_9_gram55
private theorem box26365_9_gram49_checked : box26365_9_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram49_run box26365_9_gram49_left_eq box26365_9_gram49_right_eq box26365_9_gram50_checked box26365_9_gram55_checked

def box26365_9_gram43 : Tree 12 := .split 1 0xa297 2 4 (-125357851518875) box26365_9_gram44 box26365_9_gram49
private theorem box26365_9_gram43_checked : box26365_9_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram43_run box26365_9_gram43_left_eq box26365_9_gram43_right_eq box26365_9_gram44_checked box26365_9_gram49_checked

private def box26365_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram42_right.bind (run row26365Orientation.signs 3 0x98649642a261))).map Grid.toRows)
private def box26365_9_gram58_run0 : Option (Grid 12) := box26365_9_gram58_run0Rows.map Grid.ofRows
private theorem box26365_9_gram58_run0_eq : (box26365_9_gram42_right.bind (run row26365Orientation.signs 3 0x98649642a261)) = box26365_9_gram58_run0 := by decide +kernel

private theorem box26365_9_gram58_run : box26365_9_gram42_right.bind (run row26365Orientation.signs 3 0x98649642a261) = box26365_9_gram58_run0 :=
  box26365_9_gram58_run0_eq

private def box26365_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram58_run0 0 0 2 4 (-125357851518875) false).map Grid.toRows)
private def box26365_9_gram58_left : Option (Grid 12) := box26365_9_gram58_leftRows.map Grid.ofRows
private theorem box26365_9_gram58_left_eq : splitChild? row26365Orientation.signs box26365_9_gram58_run0 0 0 2 4 (-125357851518875) false = box26365_9_gram58_left := by decide +kernel

private def box26365_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram58_run0 0 0 2 4 (-125357851518875) true).map Grid.toRows)
private def box26365_9_gram58_right : Option (Grid 12) := box26365_9_gram58_rightRows.map Grid.ofRows
private theorem box26365_9_gram58_right_eq : splitChild? row26365Orientation.signs box26365_9_gram58_run0 0 0 2 4 (-125357851518875) true = box26365_9_gram58_right := by decide +kernel

private def box26365_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram58_left.bind (run row26365Orientation.signs 32 0xa297a186a165a953a96265a1a251a821a321a297a386a186a953a821a321a297a386a165a953a96265a1a251a821a321a386a186a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3219140a386a186a165907265a1a951a821a165709265a1a2519041634091407096a18663946094529376929642904284329132a82132402140))).map Grid.toRows)
private def box26365_9_gram59_run0 : Option (Grid 12) := box26365_9_gram59_run0Rows.map Grid.ofRows
private theorem box26365_9_gram59_run0_eq : (box26365_9_gram58_left.bind (run row26365Orientation.signs 32 0xa297a186a165a953a96265a1a251a821a321a297a386a186a953a821a321a297a386a165a953a96265a1a251a821a321a386a186a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3219140a386a186a165907265a1a951a821a165709265a1a2519041634091407096a18663946094529376929642904284329132a82132402140)) = box26365_9_gram59_run0 := by decide +kernel

private def box26365_9_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram59_run0.bind (run row26365Orientation.signs 32 0xa297a186a165a953a96265a1a251a821a321a297a386a186a953a821a321a297a386a165a953a96265a1a251a821a321a386a186a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a953))).map Grid.toRows)
private def box26365_9_gram59_run32 : Option (Grid 12) := box26365_9_gram59_run32Rows.map Grid.ofRows
private theorem box26365_9_gram59_run32_eq : (box26365_9_gram59_run0.bind (run row26365Orientation.signs 32 0xa297a186a165a953a96265a1a251a821a321a297a386a186a953a821a321a297a386a165a953a96265a1a251a821a321a386a186a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a953)) = box26365_9_gram59_run32 := by decide +kernel

private def box26365_9_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram59_run32.bind (run row26365Orientation.signs 32 0xa297a186a165a953a96265a1a251a821a321a297a386a186a953a821a321a297a386a165a953a96265a1a251a821a321a386a186a251a821a297a186a165a953a96265a1a251a821a321))).map Grid.toRows)
private def box26365_9_gram59_run64 : Option (Grid 12) := box26365_9_gram59_run64Rows.map Grid.ofRows
private theorem box26365_9_gram59_run64_eq : (box26365_9_gram59_run32.bind (run row26365Orientation.signs 32 0xa297a186a165a953a96265a1a251a821a321a297a386a186a953a821a321a297a386a165a953a96265a1a251a821a321a386a186a251a821a297a186a165a953a96265a1a251a821a321)) = box26365_9_gram59_run64 := by decide +kernel

private def box26365_9_gram59_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram59_run64.bind (run row26365Orientation.signs 5 0xa297a186a165a953a962))).map Grid.toRows)
private def box26365_9_gram59_run96 : Option (Grid 12) := box26365_9_gram59_run96Rows.map Grid.ofRows
private theorem box26365_9_gram59_run96_eq : (box26365_9_gram59_run64.bind (run row26365Orientation.signs 5 0xa297a186a165a953a962)) = box26365_9_gram59_run96 := by decide +kernel

private theorem box26365_9_gram59_run : box26365_9_gram58_left.bind (run row26365Orientation.signs 101 0xa297a186a165a953a96265a1a251a821a321a297a386a186a953a821a321a297a386a165a953a96265a1a251a821a321a386a186a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3219140a386a186a165907265a1a951a821a165709265a1a2519041634091407096a18663946094529376929642904284329132a82132402140) = box26365_9_gram59_run96 :=
  run_from_eq row26365Orientation.signs 32 69 0xa297a186a165a953a96265a1a251a821a321a297a386a186a953a821a321a297a386a165a953a96265a1a251a821a321a386a186a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3219140a386a186a165907265a1a951a821a165709265a1a2519041634091407096a18663946094529376929642904284329132a82132402140 box26365_9_gram59_run0_eq (run_from_eq row26365Orientation.signs 32 37 0xa297a186a165a953a96265a1a251a821a321a297a386a186a953a821a321a297a386a165a953a96265a1a251a821a321a386a186a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a953 box26365_9_gram59_run32_eq (run_from_eq row26365Orientation.signs 32 5 0xa297a186a165a953a96265a1a251a821a321a297a386a186a953a821a321a297a386a165a953a96265a1a251a821a321a386a186a251a821a297a186a165a953a96265a1a251a821a321 box26365_9_gram59_run64_eq (box26365_9_gram59_run96_eq)))

private def box26365_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram59_run96 0 0 2 9 (-126910126743999) false).map Grid.toRows)
private def box26365_9_gram59_left : Option (Grid 12) := box26365_9_gram59_leftRows.map Grid.ofRows
private theorem box26365_9_gram59_left_eq : splitChild? row26365Orientation.signs box26365_9_gram59_run96 0 0 2 9 (-126910126743999) false = box26365_9_gram59_left := by decide +kernel

private def box26365_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram59_run96 0 0 2 9 (-126910126743999) true).map Grid.toRows)
private def box26365_9_gram59_right : Option (Grid 12) := box26365_9_gram59_rightRows.map Grid.ofRows
private theorem box26365_9_gram59_right_eq : splitChild? row26365Orientation.signs box26365_9_gram59_run96 0 0 2 9 (-126910126743999) true = box26365_9_gram59_right := by decide +kernel

private def box26365_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram59_left.bind (run row26365Orientation.signs 20 0x806484938043609296a19861a951934190418431914081a6a18691a5a1959072a9629642a251a821))).map Grid.toRows)
private def box26365_9_gram60_run0 : Option (Grid 12) := box26365_9_gram60_run0Rows.map Grid.ofRows
private theorem box26365_9_gram60_run0_eq : (box26365_9_gram59_left.bind (run row26365Orientation.signs 20 0x806484938043609296a19861a951934190418431914081a6a18691a5a1959072a9629642a251a821)) = box26365_9_gram60_run0 := by decide +kernel

private theorem box26365_9_gram60_run : box26365_9_gram59_left.bind (run row26365Orientation.signs 20 0x806484938043609296a19861a951934190418431914081a6a18691a5a1959072a9629642a251a821) = box26365_9_gram60_run0 :=
  box26365_9_gram60_run0_eq

def box26365_9_gram60 : Tree 12 := .close 20 0x806484938043609296a19861a951934190418431914081a6a18691a5a1959072a9629642a251a821
private theorem box26365_9_gram60_checked : box26365_9_gram60.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram59_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram60_run (by decide +kernel)

private def box26365_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram59_right.bind (run row26365Orientation.signs 5 0x931091a5a96296429042))).map Grid.toRows)
private def box26365_9_gram61_run0 : Option (Grid 12) := box26365_9_gram61_run0Rows.map Grid.ofRows
private theorem box26365_9_gram61_run0_eq : (box26365_9_gram59_right.bind (run row26365Orientation.signs 5 0x931091a5a96296429042)) = box26365_9_gram61_run0 := by decide +kernel

private theorem box26365_9_gram61_run : box26365_9_gram59_right.bind (run row26365Orientation.signs 5 0x931091a5a96296429042) = box26365_9_gram61_run0 :=
  box26365_9_gram61_run0_eq

def box26365_9_gram61 : Tree 12 := .close 5 0x931091a5a96296429042
private theorem box26365_9_gram61_checked : box26365_9_gram61.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram59_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram61_run (by decide +kernel)

def box26365_9_gram59 : Tree 12 := .split 101 0xa297a186a165a953a96265a1a251a821a321a297a386a186a953a821a321a297a386a165a953a96265a1a251a821a321a386a186a251a821a297a186a165a953a96265a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a321a297a386a186a165a95365a1a251a821a3219140a386a186a165907265a1a951a821a165709265a1a2519041634091407096a18663946094529376929642904284329132a82132402140 2 9 (-126910126743999) box26365_9_gram60 box26365_9_gram61
private theorem box26365_9_gram59_checked : box26365_9_gram59.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram59_run box26365_9_gram59_left_eq box26365_9_gram59_right_eq box26365_9_gram60_checked box26365_9_gram61_checked

private def box26365_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram58_right.bind (run row26365Orientation.signs 7 0x70966394a2647692609296429042))).map Grid.toRows)
private def box26365_9_gram62_run0 : Option (Grid 12) := box26365_9_gram62_run0Rows.map Grid.ofRows
private theorem box26365_9_gram62_run0_eq : (box26365_9_gram58_right.bind (run row26365Orientation.signs 7 0x70966394a2647692609296429042)) = box26365_9_gram62_run0 := by decide +kernel

private theorem box26365_9_gram62_run : box26365_9_gram58_right.bind (run row26365Orientation.signs 7 0x70966394a2647692609296429042) = box26365_9_gram62_run0 :=
  box26365_9_gram62_run0_eq

private def box26365_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram62_run0 0 0 2 9 (-126910126743999) false).map Grid.toRows)
private def box26365_9_gram62_left : Option (Grid 12) := box26365_9_gram62_leftRows.map Grid.ofRows
private theorem box26365_9_gram62_left_eq : splitChild? row26365Orientation.signs box26365_9_gram62_run0 0 0 2 9 (-126910126743999) false = box26365_9_gram62_left := by decide +kernel

private def box26365_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram62_run0 0 0 2 9 (-126910126743999) true).map Grid.toRows)
private def box26365_9_gram62_right : Option (Grid 12) := box26365_9_gram62_rightRows.map Grid.ofRows
private theorem box26365_9_gram62_right_eq : splitChild? row26365Orientation.signs box26365_9_gram62_run0 0 0 2 9 (-126910126743999) true = box26365_9_gram62_right := by decide +kernel

private def box26365_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram62_left.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a186a16565a1a261a821a297a951a186a165a261a821a297a1862194a951a8219140a297a18665939072a951a82163409140a186a16521946593709260929041a821634091307096a16563946593529390729642))).map Grid.toRows)
private def box26365_9_gram63_run0 : Option (Grid 12) := box26365_9_gram63_run0Rows.map Grid.ofRows
private theorem box26365_9_gram63_run0_eq : (box26365_9_gram62_left.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a186a16565a1a261a821a297a951a186a165a261a821a297a1862194a951a8219140a297a18665939072a951a82163409140a186a16521946593709260929041a821634091307096a16563946593529390729642)) = box26365_9_gram63_run0 := by decide +kernel

private def box26365_9_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram63_run0.bind (run row26365Orientation.signs 31 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a186a16565a1a261a821a297a951a186a165a261))).map Grid.toRows)
private def box26365_9_gram63_run32 : Option (Grid 12) := box26365_9_gram63_run32Rows.map Grid.ofRows
private theorem box26365_9_gram63_run32_eq : (box26365_9_gram63_run0.bind (run row26365Orientation.signs 31 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a186a16565a1a261a821a297a951a186a165a261)) = box26365_9_gram63_run32 := by decide +kernel

private theorem box26365_9_gram63_run : box26365_9_gram62_left.bind (run row26365Orientation.signs 63 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a186a16565a1a261a821a297a951a186a165a261a821a297a1862194a951a8219140a297a18665939072a951a82163409140a186a16521946593709260929041a821634091307096a16563946593529390729642) = box26365_9_gram63_run32 :=
  run_from_eq row26365Orientation.signs 32 31 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a186a16565a1a261a821a297a951a186a165a261a821a297a1862194a951a8219140a297a18665939072a951a82163409140a186a16521946593709260929041a821634091307096a16563946593529390729642 box26365_9_gram63_run0_eq (box26365_9_gram63_run32_eq)

private def box26365_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram63_run32 0 0 2 4 (-116952122294024) false).map Grid.toRows)
private def box26365_9_gram63_left : Option (Grid 12) := box26365_9_gram63_leftRows.map Grid.ofRows
private theorem box26365_9_gram63_left_eq : splitChild? row26365Orientation.signs box26365_9_gram63_run32 0 0 2 4 (-116952122294024) false = box26365_9_gram63_left := by decide +kernel

private def box26365_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_9_gram63_run32 0 0 2 4 (-116952122294024) true).map Grid.toRows)
private def box26365_9_gram63_right : Option (Grid 12) := box26365_9_gram63_rightRows.map Grid.ofRows
private theorem box26365_9_gram63_right_eq : splitChild? row26365Orientation.signs box26365_9_gram63_run32 0 0 2 4 (-116952122294024) true = box26365_9_gram63_right := by decide +kernel

private def box26365_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram63_left.bind (run row26365Orientation.signs 32 0xa186a1956194a962a281a861a821a297a18691a5a195a953a962a251a821a321a297a386a186a16563946194219452936392964265a1a951a251a82132402140))).map Grid.toRows)
private def box26365_9_gram64_run0 : Option (Grid 12) := box26365_9_gram64_run0Rows.map Grid.ofRows
private theorem box26365_9_gram64_run0_eq : (box26365_9_gram63_left.bind (run row26365Orientation.signs 32 0xa186a1956194a962a281a861a821a297a18691a5a195a953a962a251a821a321a297a386a186a16563946194219452936392964265a1a951a251a82132402140)) = box26365_9_gram64_run0 := by decide +kernel

private theorem box26365_9_gram64_run : box26365_9_gram63_left.bind (run row26365Orientation.signs 32 0xa186a1956194a962a281a861a821a297a18691a5a195a953a962a251a821a321a297a386a186a16563946194219452936392964265a1a951a251a82132402140) = box26365_9_gram64_run0 :=
  box26365_9_gram64_run0_eq

def box26365_9_gram64 : Tree 12 := .close 32 0xa186a1956194a962a281a861a821a297a18691a5a195a953a962a251a821a321a297a386a186a16563946194219452936392964265a1a951a251a82132402140
private theorem box26365_9_gram64_checked : box26365_9_gram64.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box26365_9_gram64_run (by decide +kernel)

private def box26365_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram63_right.bind (run row26365Orientation.signs 1 0x9240))).map Grid.toRows)
private def box26365_9_gram65_run0 : Option (Grid 12) := box26365_9_gram65_run0Rows.map Grid.ofRows
private theorem box26365_9_gram65_run0_eq : (box26365_9_gram63_right.bind (run row26365Orientation.signs 1 0x9240)) = box26365_9_gram65_run0 := by decide +kernel

private theorem box26365_9_gram65_run : box26365_9_gram63_right.bind (run row26365Orientation.signs 1 0x9240) = box26365_9_gram65_run0 :=
  box26365_9_gram65_run0_eq

def box26365_9_gram65 : Tree 12 := .close 1 0x9240
private theorem box26365_9_gram65_checked : box26365_9_gram65.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram65_run (by decide +kernel)

def box26365_9_gram63 : Tree 12 := .split 63 0xa297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a297a186a16565a1a261a951a821a186a16565a1a261a821a297a951a186a165a261a821a297a1862194a951a8219140a297a18665939072a951a82163409140a186a16521946593709260929041a821634091307096a16563946593529390729642 2 4 (-116952122294024) box26365_9_gram64 box26365_9_gram65
private theorem box26365_9_gram63_checked : box26365_9_gram63.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box26365_9_gram63_run box26365_9_gram63_left_eq box26365_9_gram63_right_eq box26365_9_gram64_checked box26365_9_gram65_checked

private def box26365_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram62_right.bind (run row26365Orientation.signs 32 0x8031802181a6a1952194a953a962a84284328132a251a3215321964032409140614021403210a386a186a3762194529390726042a82132909340634091406140a1652194736465937492709260929072964290429132))).map Grid.toRows)
private def box26365_9_gram66_run0 : Option (Grid 12) := box26365_9_gram66_run0Rows.map Grid.ofRows
private theorem box26365_9_gram66_run0_eq : (box26365_9_gram62_right.bind (run row26365Orientation.signs 32 0x8031802181a6a1952194a953a962a84284328132a251a3215321964032409140614021403210a386a186a3762194529390726042a82132909340634091406140a1652194736465937492709260929072964290429132)) = box26365_9_gram66_run0 := by decide +kernel

private def box26365_9_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_9_gram66_run0.bind (run row26365Orientation.signs 11 0x8031802181a6a1952194a953a962a84284328132a251))).map Grid.toRows)
private def box26365_9_gram66_run32 : Option (Grid 12) := box26365_9_gram66_run32Rows.map Grid.ofRows
private theorem box26365_9_gram66_run32_eq : (box26365_9_gram66_run0.bind (run row26365Orientation.signs 11 0x8031802181a6a1952194a953a962a84284328132a251)) = box26365_9_gram66_run32 := by decide +kernel

private theorem box26365_9_gram66_run : box26365_9_gram62_right.bind (run row26365Orientation.signs 43 0x8031802181a6a1952194a953a962a84284328132a251a3215321964032409140614021403210a386a186a3762194529390726042a82132909340634091406140a1652194736465937492709260929072964290429132) = box26365_9_gram66_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0x8031802181a6a1952194a953a962a84284328132a251a3215321964032409140614021403210a386a186a3762194529390726042a82132909340634091406140a1652194736465937492709260929072964290429132 box26365_9_gram66_run0_eq (box26365_9_gram66_run32_eq)

def box26365_9_gram66 : Tree 12 := .close 43 0x8031802181a6a1952194a953a962a84284328132a251a3215321964032409140614021403210a386a186a3762194529390726042a82132909340634091406140a1652194736465937492709260929072964290429132
private theorem box26365_9_gram66_checked : box26365_9_gram66.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box26365_9_gram66_run (by decide +kernel)

def box26365_9_gram62 : Tree 12 := .split 7 0x70966394a2647692609296429042 2 9 (-126910126743999) box26365_9_gram63 box26365_9_gram66
private theorem box26365_9_gram62_checked : box26365_9_gram62.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram58_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram62_run box26365_9_gram62_left_eq box26365_9_gram62_right_eq box26365_9_gram63_checked box26365_9_gram66_checked

def box26365_9_gram58 : Tree 12 := .split 3 0x98649642a261 2 4 (-125357851518875) box26365_9_gram59 box26365_9_gram62
private theorem box26365_9_gram58_checked : box26365_9_gram58.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram58_run box26365_9_gram58_left_eq box26365_9_gram58_right_eq box26365_9_gram59_checked box26365_9_gram62_checked

def box26365_9_gram42 : Tree 12 := .split 1 0xa165 2 9 (-138420428953119) box26365_9_gram43 box26365_9_gram58
private theorem box26365_9_gram42_checked : box26365_9_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram42_run box26365_9_gram42_left_eq box26365_9_gram42_right_eq box26365_9_gram43_checked box26365_9_gram58_checked

def box26365_9_gram40 : Tree 12 := .split 0 0x0 2 4 (-142169309968577) box26365_9_gram41 box26365_9_gram42
theorem box26365_9_gram40_checked : box26365_9_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_9_gram40_run box26365_9_gram40_left_eq box26365_9_gram40_right_eq box26365_9_gram41_checked box26365_9_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
