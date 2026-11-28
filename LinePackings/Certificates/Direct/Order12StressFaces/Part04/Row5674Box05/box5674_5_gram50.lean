module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box05.Bounds

/-! # Gram checks for row 5674 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram2_right.bind (run row5674Orientation.signs 8 0x90322130321082b5b2939063603293212130321091322130321021303296))).map Grid.toRows)
private def box5674_5_gram50_run0 : Option (Grid 12) := box5674_5_gram50_run0Rows.map Grid.ofRows
private theorem box5674_5_gram50_run0_eq : (box5674_5_gram2_right.bind (run row5674Orientation.signs 8 0x90322130321082b5b2939063603293212130321091322130321021303296)) = box5674_5_gram50_run0 := by decide +kernel

private def box5674_5_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram50_run0.bind (run row5674Orientation.signs 7 0x90322130321082b5b29390636032))).map Grid.toRows)
private def box5674_5_gram50_run8 : Option (Grid 12) := box5674_5_gram50_run8Rows.map Grid.ofRows
private theorem box5674_5_gram50_run8_eq : (box5674_5_gram50_run0.bind (run row5674Orientation.signs 7 0x90322130321082b5b29390636032)) = box5674_5_gram50_run8 := by decide +kernel

private theorem box5674_5_gram50_run : box5674_5_gram2_right.bind (run row5674Orientation.signs 15 0x90322130321082b5b2939063603293212130321091322130321021303296) = box5674_5_gram50_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x90322130321082b5b2939063603293212130321091322130321021303296 box5674_5_gram50_run0_eq (box5674_5_gram50_run8_eq)

private def box5674_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram50_run8 0 0 7 9 (-159249262494504) false).map Grid.toRows)
private def box5674_5_gram50_left : Option (Grid 12) := box5674_5_gram50_leftRows.map Grid.ofRows
private theorem box5674_5_gram50_left_eq : splitChild? row5674Orientation.signs box5674_5_gram50_run8 0 0 7 9 (-159249262494504) false = box5674_5_gram50_left := by decide +kernel

private def box5674_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram50_run8 0 0 7 9 (-159249262494504) true).map Grid.toRows)
private def box5674_5_gram50_right : Option (Grid 12) := box5674_5_gram50_rightRows.map Grid.ofRows
private theorem box5674_5_gram50_right_eq : splitChild? row5674Orientation.signs box5674_5_gram50_run8 0 0 7 9 (-159249262494504) true = box5674_5_gram50_right := by decide +kernel

private def box5674_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram50_left.bind (run row5674Orientation.signs 8 0xb184b497b932b2a3a295a2b3ba93b16295b8b932819274a998a7a397))).map Grid.toRows)
private def box5674_5_gram51_run0 : Option (Grid 12) := box5674_5_gram51_run0Rows.map Grid.ofRows
private theorem box5674_5_gram51_run0_eq : (box5674_5_gram50_left.bind (run row5674Orientation.signs 8 0xb184b497b932b2a3a295a2b3ba93b16295b8b932819274a998a7a397)) = box5674_5_gram51_run0 := by decide +kernel

private def box5674_5_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram51_run0.bind (run row5674Orientation.signs 6 0xb184b497b932b2a3a295a2b3))).map Grid.toRows)
private def box5674_5_gram51_run8 : Option (Grid 12) := box5674_5_gram51_run8Rows.map Grid.ofRows
private theorem box5674_5_gram51_run8_eq : (box5674_5_gram51_run0.bind (run row5674Orientation.signs 6 0xb184b497b932b2a3a295a2b3)) = box5674_5_gram51_run8 := by decide +kernel

private theorem box5674_5_gram51_run : box5674_5_gram50_left.bind (run row5674Orientation.signs 14 0xb184b497b932b2a3a295a2b3ba93b16295b8b932819274a998a7a397) = box5674_5_gram51_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0xb184b497b932b2a3a295a2b3ba93b16295b8b932819274a998a7a397 box5674_5_gram51_run0_eq (box5674_5_gram51_run8_eq)

private def box5674_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram51_run8 0 0 1 9 (71728572218312) false).map Grid.toRows)
private def box5674_5_gram51_left : Option (Grid 12) := box5674_5_gram51_leftRows.map Grid.ofRows
private theorem box5674_5_gram51_left_eq : splitChild? row5674Orientation.signs box5674_5_gram51_run8 0 0 1 9 (71728572218312) false = box5674_5_gram51_left := by decide +kernel

private def box5674_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram51_run8 0 0 1 9 (71728572218312) true).map Grid.toRows)
private def box5674_5_gram51_right : Option (Grid 12) := box5674_5_gram51_rightRows.map Grid.ofRows
private theorem box5674_5_gram51_right_eq : splitChild? row5674Orientation.signs box5674_5_gram51_run8 0 0 1 9 (71728572218312) true = box5674_5_gram51_right := by decide +kernel

private def box5674_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram51_left.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3a3b2b3a2ba32a397b396a2b3ba939321))).map Grid.toRows)
private def box5674_5_gram52_run0 : Option (Grid 12) := box5674_5_gram52_run0Rows.map Grid.ofRows
private theorem box5674_5_gram52_run0_eq : (box5674_5_gram51_left.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3a3b2b3a2ba32a397b396a2b3ba939321)) = box5674_5_gram52_run0 := by decide +kernel

private def box5674_5_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram52_run0.bind (run row5674Orientation.signs 3 0x92a5a2b3b2a3))).map Grid.toRows)
private def box5674_5_gram52_run8 : Option (Grid 12) := box5674_5_gram52_run8Rows.map Grid.ofRows
private theorem box5674_5_gram52_run8_eq : (box5674_5_gram52_run0.bind (run row5674Orientation.signs 3 0x92a5a2b3b2a3)) = box5674_5_gram52_run8 := by decide +kernel

private theorem box5674_5_gram52_run : box5674_5_gram51_left.bind (run row5674Orientation.signs 11 0x92a5a2b3b2a3a3b2b3a2ba32a397b396a2b3ba939321) = box5674_5_gram52_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x92a5a2b3b2a3a3b2b3a2ba32a397b396a2b3ba939321 box5674_5_gram52_run0_eq (box5674_5_gram52_run8_eq)

def box5674_5_gram52 : Tree 12 := .close 11 0x92a5a2b3b2a3a3b2b3a2ba32a397b396a2b3ba939321
private theorem box5674_5_gram52_checked : box5674_5_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram52_run (by decide +kernel)

private def box5674_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram51_right.bind (run row5674Orientation.signs 8 0xb1848192b1628291b2618241b4704210b796b1947693b162b062b932b29140919321))).map Grid.toRows)
private def box5674_5_gram53_run0 : Option (Grid 12) := box5674_5_gram53_run0Rows.map Grid.ofRows
private theorem box5674_5_gram53_run0_eq : (box5674_5_gram51_right.bind (run row5674Orientation.signs 8 0xb1848192b1628291b2618241b4704210b796b1947693b162b062b932b29140919321)) = box5674_5_gram53_run0 := by decide +kernel

private def box5674_5_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram53_run0.bind (run row5674Orientation.signs 8 0xb1848192b1628291b2618241b4704210b796))).map Grid.toRows)
private def box5674_5_gram53_run8 : Option (Grid 12) := box5674_5_gram53_run8Rows.map Grid.ofRows
private theorem box5674_5_gram53_run8_eq : (box5674_5_gram53_run0.bind (run row5674Orientation.signs 8 0xb1848192b1628291b2618241b4704210b796)) = box5674_5_gram53_run8 := by decide +kernel

private def box5674_5_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram53_run8.bind (run row5674Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5674_5_gram53_run16 : Option (Grid 12) := box5674_5_gram53_run16Rows.map Grid.ofRows
private theorem box5674_5_gram53_run16_eq : (box5674_5_gram53_run8.bind (run row5674Orientation.signs 1 0xb184)) = box5674_5_gram53_run16 := by decide +kernel

private theorem box5674_5_gram53_run : box5674_5_gram51_right.bind (run row5674Orientation.signs 17 0xb1848192b1628291b2618241b4704210b796b1947693b162b062b932b29140919321) = box5674_5_gram53_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xb1848192b1628291b2618241b4704210b796b1947693b162b062b932b29140919321 box5674_5_gram53_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xb1848192b1628291b2618241b4704210b796 box5674_5_gram53_run8_eq (box5674_5_gram53_run16_eq))

def box5674_5_gram53 : Tree 12 := .close 17 0xb1848192b1628291b2618241b4704210b796b1947693b162b062b932b29140919321
private theorem box5674_5_gram53_checked : box5674_5_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram53_run (by decide +kernel)

def box5674_5_gram51 : Tree 12 := .split 14 0xb184b497b932b2a3a295a2b3ba93b16295b8b932819274a998a7a397 1 9 (71728572218312) box5674_5_gram52 box5674_5_gram53
private theorem box5674_5_gram51_checked : box5674_5_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram50_left = true :=
  Tree.checkToFrom_split_eq box5674_5_gram51_run box5674_5_gram51_left_eq box5674_5_gram51_right_eq box5674_5_gram52_checked box5674_5_gram53_checked

private def box5674_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram50_right.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_5_gram54_run0 : Option (Grid 12) := box5674_5_gram54_run0Rows.map Grid.ofRows
private theorem box5674_5_gram54_run0_eq : (box5674_5_gram50_right.bind (run row5674Orientation.signs 1 0xa397)) = box5674_5_gram54_run0 := by decide +kernel

private theorem box5674_5_gram54_run : box5674_5_gram50_right.bind (run row5674Orientation.signs 1 0xa397) = box5674_5_gram54_run0 :=
  box5674_5_gram54_run0_eq

private def box5674_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram54_run0 0 0 1 9 (71728572218312) false).map Grid.toRows)
private def box5674_5_gram54_left : Option (Grid 12) := box5674_5_gram54_leftRows.map Grid.ofRows
private theorem box5674_5_gram54_left_eq : splitChild? row5674Orientation.signs box5674_5_gram54_run0 0 0 1 9 (71728572218312) false = box5674_5_gram54_left := by decide +kernel

private def box5674_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram54_run0 0 0 1 9 (71728572218312) true).map Grid.toRows)
private def box5674_5_gram54_right : Option (Grid 12) := box5674_5_gram54_rightRows.map Grid.ofRows
private theorem box5674_5_gram54_right_eq : splitChild? row5674Orientation.signs box5674_5_gram54_run0 0 0 1 9 (71728572218312) true = box5674_5_gram54_right := by decide +kernel

private def box5674_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram54_left.bind (run row5674Orientation.signs 8 0xba3232bab2a5a2b3b2a3b3a2ba32a295a2b3b2a3ba93a3b295a2b932a397b396a2b3ba93b293b9329321))).map Grid.toRows)
private def box5674_5_gram55_run0 : Option (Grid 12) := box5674_5_gram55_run0Rows.map Grid.ofRows
private theorem box5674_5_gram55_run0_eq : (box5674_5_gram54_left.bind (run row5674Orientation.signs 8 0xba3232bab2a5a2b3b2a3b3a2ba32a295a2b3b2a3ba93a3b295a2b932a397b396a2b3ba93b293b9329321)) = box5674_5_gram55_run0 := by decide +kernel

private def box5674_5_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram55_run0.bind (run row5674Orientation.signs 8 0xba3232bab2a5a2b3b2a3b3a2ba32a295a2b3b2a3ba93a3b295a2))).map Grid.toRows)
private def box5674_5_gram55_run8 : Option (Grid 12) := box5674_5_gram55_run8Rows.map Grid.ofRows
private theorem box5674_5_gram55_run8_eq : (box5674_5_gram55_run0.bind (run row5674Orientation.signs 8 0xba3232bab2a5a2b3b2a3b3a2ba32a295a2b3b2a3ba93a3b295a2)) = box5674_5_gram55_run8 := by decide +kernel

private def box5674_5_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram55_run8.bind (run row5674Orientation.signs 5 0xba3232bab2a5a2b3b2a3))).map Grid.toRows)
private def box5674_5_gram55_run16 : Option (Grid 12) := box5674_5_gram55_run16Rows.map Grid.ofRows
private theorem box5674_5_gram55_run16_eq : (box5674_5_gram55_run8.bind (run row5674Orientation.signs 5 0xba3232bab2a5a2b3b2a3)) = box5674_5_gram55_run16 := by decide +kernel

private theorem box5674_5_gram55_run : box5674_5_gram54_left.bind (run row5674Orientation.signs 21 0xba3232bab2a5a2b3b2a3b3a2ba32a295a2b3b2a3ba93a3b295a2b932a397b396a2b3ba93b293b9329321) = box5674_5_gram55_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0xba3232bab2a5a2b3b2a3b3a2ba32a295a2b3b2a3ba93a3b295a2b932a397b396a2b3ba93b293b9329321 box5674_5_gram55_run0_eq (run_from_eq row5674Orientation.signs 8 5 0xba3232bab2a5a2b3b2a3b3a2ba32a295a2b3b2a3ba93a3b295a2 box5674_5_gram55_run8_eq (box5674_5_gram55_run16_eq))

def box5674_5_gram55 : Tree 12 := .close 21 0xba3232bab2a5a2b3b2a3b3a2ba32a295a2b3b2a3ba93a3b295a2b932a397b396a2b3ba93b293b9329321
private theorem box5674_5_gram55_checked : box5674_5_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram55_run (by decide +kernel)

private def box5674_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram54_right.bind (run row5674Orientation.signs 4 0xa29595b6b93253a7))).map Grid.toRows)
private def box5674_5_gram56_run0 : Option (Grid 12) := box5674_5_gram56_run0Rows.map Grid.ofRows
private theorem box5674_5_gram56_run0_eq : (box5674_5_gram54_right.bind (run row5674Orientation.signs 4 0xa29595b6b93253a7)) = box5674_5_gram56_run0 := by decide +kernel

private theorem box5674_5_gram56_run : box5674_5_gram54_right.bind (run row5674Orientation.signs 4 0xa29595b6b93253a7) = box5674_5_gram56_run0 :=
  box5674_5_gram56_run0_eq

private def box5674_5_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram56_run0 0 0 3 9 (-98498888758963) false).map Grid.toRows)
private def box5674_5_gram56_left : Option (Grid 12) := box5674_5_gram56_leftRows.map Grid.ofRows
private theorem box5674_5_gram56_left_eq : splitChild? row5674Orientation.signs box5674_5_gram56_run0 0 0 3 9 (-98498888758963) false = box5674_5_gram56_left := by decide +kernel

private def box5674_5_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram56_run0 0 0 3 9 (-98498888758963) true).map Grid.toRows)
private def box5674_5_gram56_right : Option (Grid 12) := box5674_5_gram56_rightRows.map Grid.ofRows
private theorem box5674_5_gram56_right_eq : splitChild? row5674Orientation.signs box5674_5_gram56_run0 0 0 3 9 (-98498888758963) true = box5674_5_gram56_right := by decide +kernel

private def box5674_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram56_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3a3b2b3a2ba3232b1b261a295b19495a2b3a2b162b932b430a295a2b3b2a3ba93a3b295a2b062b9324091b396a2b3ba93b2939063b9324391))).map Grid.toRows)
private def box5674_5_gram57_run0 : Option (Grid 12) := box5674_5_gram57_run0Rows.map Grid.ofRows
private theorem box5674_5_gram57_run0_eq : (box5674_5_gram56_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3a3b2b3a2ba3232b1b261a295b19495a2b3a2b162b932b430a295a2b3b2a3ba93a3b295a2b062b9324091b396a2b3ba93b2939063b9324391)) = box5674_5_gram57_run0 := by decide +kernel

private def box5674_5_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram57_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3a3b2b3a2ba3232b1b261a295b19495a2b3a2b162b932b430a295a2b3b2a3ba93a3b295a2b062b932))).map Grid.toRows)
private def box5674_5_gram57_run8 : Option (Grid 12) := box5674_5_gram57_run8Rows.map Grid.ofRows
private theorem box5674_5_gram57_run8_eq : (box5674_5_gram57_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3a3b2b3a2ba3232b1b261a295b19495a2b3a2b162b932b430a295a2b3b2a3ba93a3b295a2b062b932)) = box5674_5_gram57_run8 := by decide +kernel

private def box5674_5_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram57_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3a3b2b3a2ba3232b1b261a295b19495a2b3a2b162b932b430))).map Grid.toRows)
private def box5674_5_gram57_run16 : Option (Grid 12) := box5674_5_gram57_run16Rows.map Grid.ofRows
private theorem box5674_5_gram57_run16_eq : (box5674_5_gram57_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3a3b2b3a2ba3232b1b261a295b19495a2b3a2b162b932b430)) = box5674_5_gram57_run16 := by decide +kernel

private def box5674_5_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram57_run16.bind (run row5674Orientation.signs 7 0x329692a5a2b3a3b2b3a2ba3232b1))).map Grid.toRows)
private def box5674_5_gram57_run24 : Option (Grid 12) := box5674_5_gram57_run24Rows.map Grid.ofRows
private theorem box5674_5_gram57_run24_eq : (box5674_5_gram57_run16.bind (run row5674Orientation.signs 7 0x329692a5a2b3a3b2b3a2ba3232b1)) = box5674_5_gram57_run24 := by decide +kernel

private theorem box5674_5_gram57_run : box5674_5_gram56_left.bind (run row5674Orientation.signs 31 0x329692a5a2b3a3b2b3a2ba3232b1b261a295b19495a2b3a2b162b932b430a295a2b3b2a3ba93a3b295a2b062b9324091b396a2b3ba93b2939063b9324391) = box5674_5_gram57_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x329692a5a2b3a3b2b3a2ba3232b1b261a295b19495a2b3a2b162b932b430a295a2b3b2a3ba93a3b295a2b062b9324091b396a2b3ba93b2939063b9324391 box5674_5_gram57_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x329692a5a2b3a3b2b3a2ba3232b1b261a295b19495a2b3a2b162b932b430a295a2b3b2a3ba93a3b295a2b062b932 box5674_5_gram57_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x329692a5a2b3a3b2b3a2ba3232b1b261a295b19495a2b3a2b162b932b430 box5674_5_gram57_run16_eq (box5674_5_gram57_run24_eq)))

def box5674_5_gram57 : Tree 12 := .close 31 0x329692a5a2b3a3b2b3a2ba3232b1b261a295b19495a2b3a2b162b932b430a295a2b3b2a3ba93a3b295a2b062b9324091b396a2b3ba93b2939063b9324391
private theorem box5674_5_gram57_checked : box5674_5_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram56_left = true :=
  Tree.checkToFrom_close_eq box5674_5_gram57_run (by decide +kernel)

private def box5674_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram56_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3ba939263b932))).map Grid.toRows)
private def box5674_5_gram58_run0 : Option (Grid 12) := box5674_5_gram58_run0Rows.map Grid.ofRows
private theorem box5674_5_gram58_run0_eq : (box5674_5_gram56_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3ba939263b932)) = box5674_5_gram58_run0 := by decide +kernel

private theorem box5674_5_gram58_run : box5674_5_gram56_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3ba939263b932) = box5674_5_gram58_run0 :=
  box5674_5_gram58_run0_eq

def box5674_5_gram58 : Tree 12 := .close 8 0xba32a3973296a29595b3ba939263b932
private theorem box5674_5_gram58_checked : box5674_5_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram56_right = true :=
  Tree.checkToFrom_close_eq box5674_5_gram58_run (by decide +kernel)

def box5674_5_gram56 : Tree 12 := .split 4 0xa29595b6b93253a7 3 9 (-98498888758963) box5674_5_gram57 box5674_5_gram58
private theorem box5674_5_gram56_checked : box5674_5_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram54_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram56_run box5674_5_gram56_left_eq box5674_5_gram56_right_eq box5674_5_gram57_checked box5674_5_gram58_checked

def box5674_5_gram54 : Tree 12 := .split 1 0xa397 1 9 (71728572218312) box5674_5_gram55 box5674_5_gram56
private theorem box5674_5_gram54_checked : box5674_5_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram50_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram54_run box5674_5_gram54_left_eq box5674_5_gram54_right_eq box5674_5_gram55_checked box5674_5_gram56_checked

def box5674_5_gram50 : Tree 12 := .split 15 0x90322130321082b5b2939063603293212130321091322130321021303296 7 9 (-159249262494504) box5674_5_gram51 box5674_5_gram54
theorem box5674_5_gram50_checked : box5674_5_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_5_gram50_run box5674_5_gram50_left_eq box5674_5_gram50_right_eq box5674_5_gram51_checked box5674_5_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
