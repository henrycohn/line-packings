module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

/-! # Gram checks for row 5674 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram2_right.bind (run row5674Orientation.signs 8 0xa295321095b682b5b2939063b9329032603221303210932121303210906321303210932121303296))).map Grid.toRows)
private def box5674_8_gram56_run0 : Option (Grid 12) := box5674_8_gram56_run0Rows.map Grid.ofRows
private theorem box5674_8_gram56_run0_eq : (box5674_8_gram2_right.bind (run row5674Orientation.signs 8 0xa295321095b682b5b2939063b9329032603221303210932121303210906321303210932121303296)) = box5674_8_gram56_run0 := by decide +kernel

private def box5674_8_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram56_run0.bind (run row5674Orientation.signs 8 0xa295321095b682b5b2939063b93290326032213032109321))).map Grid.toRows)
private def box5674_8_gram56_run8 : Option (Grid 12) := box5674_8_gram56_run8Rows.map Grid.ofRows
private theorem box5674_8_gram56_run8_eq : (box5674_8_gram56_run0.bind (run row5674Orientation.signs 8 0xa295321095b682b5b2939063b93290326032213032109321)) = box5674_8_gram56_run8 := by decide +kernel

private def box5674_8_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram56_run8.bind (run row5674Orientation.signs 4 0xa295321095b682b5))).map Grid.toRows)
private def box5674_8_gram56_run16 : Option (Grid 12) := box5674_8_gram56_run16Rows.map Grid.ofRows
private theorem box5674_8_gram56_run16_eq : (box5674_8_gram56_run8.bind (run row5674Orientation.signs 4 0xa295321095b682b5)) = box5674_8_gram56_run16 := by decide +kernel

private theorem box5674_8_gram56_run : box5674_8_gram2_right.bind (run row5674Orientation.signs 20 0xa295321095b682b5b2939063b9329032603221303210932121303210906321303210932121303296) = box5674_8_gram56_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0xa295321095b682b5b2939063b9329032603221303210932121303210906321303210932121303296 box5674_8_gram56_run0_eq (run_from_eq row5674Orientation.signs 8 4 0xa295321095b682b5b2939063b93290326032213032109321 box5674_8_gram56_run8_eq (box5674_8_gram56_run16_eq))

private def box5674_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram56_run16 0 0 7 9 (-160892363325204) false).map Grid.toRows)
private def box5674_8_gram56_left : Option (Grid 12) := box5674_8_gram56_leftRows.map Grid.ofRows
private theorem box5674_8_gram56_left_eq : splitChild? row5674Orientation.signs box5674_8_gram56_run16 0 0 7 9 (-160892363325204) false = box5674_8_gram56_left := by decide +kernel

private def box5674_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram56_run16 0 0 7 9 (-160892363325204) true).map Grid.toRows)
private def box5674_8_gram56_right : Option (Grid 12) := box5674_8_gram56_rightRows.map Grid.ofRows
private theorem box5674_8_gram56_right_eq : splitChild? row5674Orientation.signs box5674_8_gram56_run16 0 0 7 9 (-160892363325204) true = box5674_8_gram56_right := by decide +kernel

private def box5674_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram56_left.bind (run row5674Orientation.signs 8 0xb184b162b497b9328192749898a7a397))).map Grid.toRows)
private def box5674_8_gram57_run0 : Option (Grid 12) := box5674_8_gram57_run0Rows.map Grid.ofRows
private theorem box5674_8_gram57_run0_eq : (box5674_8_gram56_left.bind (run row5674Orientation.signs 8 0xb184b162b497b9328192749898a7a397)) = box5674_8_gram57_run0 := by decide +kernel

private theorem box5674_8_gram57_run : box5674_8_gram56_left.bind (run row5674Orientation.signs 8 0xb184b162b497b9328192749898a7a397) = box5674_8_gram57_run0 :=
  box5674_8_gram57_run0_eq

private def box5674_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram57_run0 0 0 1 9 (71597415945018) false).map Grid.toRows)
private def box5674_8_gram57_left : Option (Grid 12) := box5674_8_gram57_leftRows.map Grid.ofRows
private theorem box5674_8_gram57_left_eq : splitChild? row5674Orientation.signs box5674_8_gram57_run0 0 0 1 9 (71597415945018) false = box5674_8_gram57_left := by decide +kernel

private def box5674_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram57_run0 0 0 1 9 (71597415945018) true).map Grid.toRows)
private def box5674_8_gram57_right : Option (Grid 12) := box5674_8_gram57_rightRows.map Grid.ofRows
private theorem box5674_8_gram57_right_eq : splitChild? row5674Orientation.signs box5674_8_gram57_run0 0 0 1 9 (71597415945018) true = box5674_8_gram57_right := by decide +kernel

private def box5674_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram57_left.bind (run row5674Orientation.signs 7 0x62b1b2612130321021b6b1848192))).map Grid.toRows)
private def box5674_8_gram58_run0 : Option (Grid 12) := box5674_8_gram58_run0Rows.map Grid.ofRows
private theorem box5674_8_gram58_run0_eq : (box5674_8_gram57_left.bind (run row5674Orientation.signs 7 0x62b1b2612130321021b6b1848192)) = box5674_8_gram58_run0 := by decide +kernel

private theorem box5674_8_gram58_run : box5674_8_gram57_left.bind (run row5674Orientation.signs 7 0x62b1b2612130321021b6b1848192) = box5674_8_gram58_run0 :=
  box5674_8_gram58_run0_eq

def box5674_8_gram58 : Tree 12 := .close 7 0x62b1b2612130321021b6b1848192
private theorem box5674_8_gram58_checked : box5674_8_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram58_run (by decide +kernel)

private def box5674_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram57_right.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3a3b2b3a28192ba528291b2618241b4704210b796a2b3ba937693b062b2914091b921))).map Grid.toRows)
private def box5674_8_gram59_run0 : Option (Grid 12) := box5674_8_gram59_run0Rows.map Grid.ofRows
private theorem box5674_8_gram59_run0_eq : (box5674_8_gram57_right.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3a3b2b3a28192ba528291b2618241b4704210b796a2b3ba937693b062b2914091b921)) = box5674_8_gram59_run0 := by decide +kernel

private def box5674_8_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram59_run0.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3a3b2b3a28192ba528291b2618241b4704210))).map Grid.toRows)
private def box5674_8_gram59_run8 : Option (Grid 12) := box5674_8_gram59_run8Rows.map Grid.ofRows
private theorem box5674_8_gram59_run8_eq : (box5674_8_gram59_run0.bind (run row5674Orientation.signs 8 0x21b6b2a5b184a2b3a3b2b3a28192ba528291b2618241b4704210)) = box5674_8_gram59_run8 := by decide +kernel

private def box5674_8_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram59_run8.bind (run row5674Orientation.signs 5 0x21b6b2a5b184a2b3a3b2))).map Grid.toRows)
private def box5674_8_gram59_run16 : Option (Grid 12) := box5674_8_gram59_run16Rows.map Grid.ofRows
private theorem box5674_8_gram59_run16_eq : (box5674_8_gram59_run8.bind (run row5674Orientation.signs 5 0x21b6b2a5b184a2b3a3b2)) = box5674_8_gram59_run16 := by decide +kernel

private theorem box5674_8_gram59_run : box5674_8_gram57_right.bind (run row5674Orientation.signs 21 0x21b6b2a5b184a2b3a3b2b3a28192ba528291b2618241b4704210b796a2b3ba937693b062b2914091b921) = box5674_8_gram59_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x21b6b2a5b184a2b3a3b2b3a28192ba528291b2618241b4704210b796a2b3ba937693b062b2914091b921 box5674_8_gram59_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x21b6b2a5b184a2b3a3b2b3a28192ba528291b2618241b4704210 box5674_8_gram59_run8_eq (box5674_8_gram59_run16_eq))

def box5674_8_gram59 : Tree 12 := .close 21 0x21b6b2a5b184a2b3a3b2b3a28192ba528291b2618241b4704210b796a2b3ba937693b062b2914091b921
private theorem box5674_8_gram59_checked : box5674_8_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram59_run (by decide +kernel)

def box5674_8_gram57 : Tree 12 := .split 8 0xb184b162b497b9328192749898a7a397 1 9 (71597415945018) box5674_8_gram58 box5674_8_gram59
private theorem box5674_8_gram57_checked : box5674_8_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram57_run box5674_8_gram57_left_eq box5674_8_gram57_right_eq box5674_8_gram58_checked box5674_8_gram59_checked

private def box5674_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram56_right.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_8_gram60_run0 : Option (Grid 12) := box5674_8_gram60_run0Rows.map Grid.ofRows
private theorem box5674_8_gram60_run0_eq : (box5674_8_gram56_right.bind (run row5674Orientation.signs 1 0xa397)) = box5674_8_gram60_run0 := by decide +kernel

private theorem box5674_8_gram60_run : box5674_8_gram56_right.bind (run row5674Orientation.signs 1 0xa397) = box5674_8_gram60_run0 :=
  box5674_8_gram60_run0_eq

private def box5674_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram60_run0 0 0 1 9 (71597415945018) false).map Grid.toRows)
private def box5674_8_gram60_left : Option (Grid 12) := box5674_8_gram60_leftRows.map Grid.ofRows
private theorem box5674_8_gram60_left_eq : splitChild? row5674Orientation.signs box5674_8_gram60_run0 0 0 1 9 (71597415945018) false = box5674_8_gram60_left := by decide +kernel

private def box5674_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram60_run0 0 0 1 9 (71597415945018) true).map Grid.toRows)
private def box5674_8_gram60_right : Option (Grid 12) := box5674_8_gram60_rightRows.map Grid.ofRows
private theorem box5674_8_gram60_right_eq : splitChild? row5674Orientation.signs box5674_8_gram60_run0 0 0 1 9 (71597415945018) true = box5674_8_gram60_right := by decide +kernel

private def box5674_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram60_left.bind (run row5674Orientation.signs 8 0x3120329692a5a2b3b2a3a3b2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a39795b6b396a2b3ba93b293b93291329321))).map Grid.toRows)
private def box5674_8_gram61_run0 : Option (Grid 12) := box5674_8_gram61_run0Rows.map Grid.ofRows
private theorem box5674_8_gram61_run0_eq : (box5674_8_gram60_left.bind (run row5674Orientation.signs 8 0x3120329692a5a2b3b2a3a3b2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a39795b6b396a2b3ba93b293b93291329321)) = box5674_8_gram61_run0 := by decide +kernel

private def box5674_8_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram61_run0.bind (run row5674Orientation.signs 8 0x3120329692a5a2b3b2a3a3b2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a397))).map Grid.toRows)
private def box5674_8_gram61_run8 : Option (Grid 12) := box5674_8_gram61_run8Rows.map Grid.ofRows
private theorem box5674_8_gram61_run8_eq : (box5674_8_gram61_run0.bind (run row5674Orientation.signs 8 0x3120329692a5a2b3b2a3a3b2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a397)) = box5674_8_gram61_run8 := by decide +kernel

private def box5674_8_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram61_run8.bind (run row5674Orientation.signs 8 0x3120329692a5a2b3b2a3a3b2b3a2ba32a295a2b3b2a3ba93a3b295a2))).map Grid.toRows)
private def box5674_8_gram61_run16 : Option (Grid 12) := box5674_8_gram61_run16Rows.map Grid.ofRows
private theorem box5674_8_gram61_run16_eq : (box5674_8_gram61_run8.bind (run row5674Orientation.signs 8 0x3120329692a5a2b3b2a3a3b2b3a2ba32a295a2b3b2a3ba93a3b295a2)) = box5674_8_gram61_run16 := by decide +kernel

private def box5674_8_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram61_run16.bind (run row5674Orientation.signs 6 0x3120329692a5a2b3b2a3a3b2))).map Grid.toRows)
private def box5674_8_gram61_run24 : Option (Grid 12) := box5674_8_gram61_run24Rows.map Grid.ofRows
private theorem box5674_8_gram61_run24_eq : (box5674_8_gram61_run16.bind (run row5674Orientation.signs 6 0x3120329692a5a2b3b2a3a3b2)) = box5674_8_gram61_run24 := by decide +kernel

private theorem box5674_8_gram61_run : box5674_8_gram60_left.bind (run row5674Orientation.signs 30 0x3120329692a5a2b3b2a3a3b2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a39795b6b396a2b3ba93b293b93291329321) = box5674_8_gram61_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0x3120329692a5a2b3b2a3a3b2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a39795b6b396a2b3ba93b293b93291329321 box5674_8_gram61_run0_eq (run_from_eq row5674Orientation.signs 8 14 0x3120329692a5a2b3b2a3a3b2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a397 box5674_8_gram61_run8_eq (run_from_eq row5674Orientation.signs 8 6 0x3120329692a5a2b3b2a3a3b2b3a2ba32a295a2b3b2a3ba93a3b295a2 box5674_8_gram61_run16_eq (box5674_8_gram61_run24_eq)))

def box5674_8_gram61 : Tree 12 := .close 30 0x3120329692a5a2b3b2a3a3b2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a39795b6b396a2b3ba93b293b93291329321
private theorem box5674_8_gram61_checked : box5674_8_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram61_run (by decide +kernel)

private theorem box5674_8_gram62_run : box5674_8_gram60_right.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram60_right :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram60_right

private def box5674_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram60_right 0 0 3 9 (-97246511579818) false).map Grid.toRows)
private def box5674_8_gram62_left : Option (Grid 12) := box5674_8_gram62_leftRows.map Grid.ofRows
private theorem box5674_8_gram62_left_eq : splitChild? row5674Orientation.signs box5674_8_gram60_right 0 0 3 9 (-97246511579818) false = box5674_8_gram62_left := by decide +kernel

private def box5674_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram60_right 0 0 3 9 (-97246511579818) true).map Grid.toRows)
private def box5674_8_gram62_right : Option (Grid 12) := box5674_8_gram62_rightRows.map Grid.ofRows
private theorem box5674_8_gram62_right_eq : splitChild? row5674Orientation.signs box5674_8_gram60_right 0 0 3 9 (-97246511579818) true = box5674_8_gram62_right := by decide +kernel

private def box5674_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram62_left.bind (run row5674Orientation.signs 8 0xba2121303296b2a592a5b194a2b3a1b3b2a3ba32b470b3a27490a295a2b3ba93b793a3b2b162b062b932a1324091a39795b6b396a2b3ba93b293a1939063b932))).map Grid.toRows)
private def box5674_8_gram63_run0 : Option (Grid 12) := box5674_8_gram63_run0Rows.map Grid.ofRows
private theorem box5674_8_gram63_run0_eq : (box5674_8_gram62_left.bind (run row5674Orientation.signs 8 0xba2121303296b2a592a5b194a2b3a1b3b2a3ba32b470b3a27490a295a2b3ba93b793a3b2b162b062b932a1324091a39795b6b396a2b3ba93b293a1939063b932)) = box5674_8_gram63_run0 := by decide +kernel

private def box5674_8_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram63_run0.bind (run row5674Orientation.signs 8 0xba2121303296b2a592a5b194a2b3a1b3b2a3ba32b470b3a27490a295a2b3ba93b793a3b2b162b062b932a1324091a397))).map Grid.toRows)
private def box5674_8_gram63_run8 : Option (Grid 12) := box5674_8_gram63_run8Rows.map Grid.ofRows
private theorem box5674_8_gram63_run8_eq : (box5674_8_gram63_run0.bind (run row5674Orientation.signs 8 0xba2121303296b2a592a5b194a2b3a1b3b2a3ba32b470b3a27490a295a2b3ba93b793a3b2b162b062b932a1324091a397)) = box5674_8_gram63_run8 := by decide +kernel

private def box5674_8_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram63_run8.bind (run row5674Orientation.signs 8 0xba2121303296b2a592a5b194a2b3a1b3b2a3ba32b470b3a27490a295a2b3ba93))).map Grid.toRows)
private def box5674_8_gram63_run16 : Option (Grid 12) := box5674_8_gram63_run16Rows.map Grid.ofRows
private theorem box5674_8_gram63_run16_eq : (box5674_8_gram63_run8.bind (run row5674Orientation.signs 8 0xba2121303296b2a592a5b194a2b3a1b3b2a3ba32b470b3a27490a295a2b3ba93)) = box5674_8_gram63_run16 := by decide +kernel

private def box5674_8_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram63_run16.bind (run row5674Orientation.signs 8 0xba2121303296b2a592a5b194a2b3a1b3))).map Grid.toRows)
private def box5674_8_gram63_run24 : Option (Grid 12) := box5674_8_gram63_run24Rows.map Grid.ofRows
private theorem box5674_8_gram63_run24_eq : (box5674_8_gram63_run16.bind (run row5674Orientation.signs 8 0xba2121303296b2a592a5b194a2b3a1b3)) = box5674_8_gram63_run24 := by decide +kernel

private theorem box5674_8_gram63_run : box5674_8_gram62_left.bind (run row5674Orientation.signs 32 0xba2121303296b2a592a5b194a2b3a1b3b2a3ba32b470b3a27490a295a2b3ba93b793a3b2b162b062b932a1324091a39795b6b396a2b3ba93b293a1939063b932) = box5674_8_gram63_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0xba2121303296b2a592a5b194a2b3a1b3b2a3ba32b470b3a27490a295a2b3ba93b793a3b2b162b062b932a1324091a39795b6b396a2b3ba93b293a1939063b932 box5674_8_gram63_run0_eq (run_from_eq row5674Orientation.signs 8 16 0xba2121303296b2a592a5b194a2b3a1b3b2a3ba32b470b3a27490a295a2b3ba93b793a3b2b162b062b932a1324091a397 box5674_8_gram63_run8_eq (run_from_eq row5674Orientation.signs 8 8 0xba2121303296b2a592a5b194a2b3a1b3b2a3ba32b470b3a27490a295a2b3ba93 box5674_8_gram63_run16_eq (box5674_8_gram63_run24_eq)))

def box5674_8_gram63 : Tree 12 := .close 32 0xba2121303296b2a592a5b194a2b3a1b3b2a3ba32b470b3a27490a295a2b3ba93b793a3b2b162b062b932a1324091a39795b6b396a2b3ba93b293a1939063b932
private theorem box5674_8_gram63_checked : box5674_8_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram62_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram63_run (by decide +kernel)

private def box5674_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram62_right.bind (run row5674Orientation.signs 7 0xba32a3973296a295ba939263b932))).map Grid.toRows)
private def box5674_8_gram64_run0 : Option (Grid 12) := box5674_8_gram64_run0Rows.map Grid.ofRows
private theorem box5674_8_gram64_run0_eq : (box5674_8_gram62_right.bind (run row5674Orientation.signs 7 0xba32a3973296a295ba939263b932)) = box5674_8_gram64_run0 := by decide +kernel

private theorem box5674_8_gram64_run : box5674_8_gram62_right.bind (run row5674Orientation.signs 7 0xba32a3973296a295ba939263b932) = box5674_8_gram64_run0 :=
  box5674_8_gram64_run0_eq

def box5674_8_gram64 : Tree 12 := .close 7 0xba32a3973296a295ba939263b932
private theorem box5674_8_gram64_checked : box5674_8_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram62_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram64_run (by decide +kernel)

def box5674_8_gram62 : Tree 12 := .split 0 0x0 3 9 (-97246511579818) box5674_8_gram63 box5674_8_gram64
private theorem box5674_8_gram62_checked : box5674_8_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram60_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram62_run box5674_8_gram62_left_eq box5674_8_gram62_right_eq box5674_8_gram63_checked box5674_8_gram64_checked

def box5674_8_gram60 : Tree 12 := .split 1 0xa397 1 9 (71597415945018) box5674_8_gram61 box5674_8_gram62
private theorem box5674_8_gram60_checked : box5674_8_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram60_run box5674_8_gram60_left_eq box5674_8_gram60_right_eq box5674_8_gram61_checked box5674_8_gram62_checked

def box5674_8_gram56 : Tree 12 := .split 20 0xa295321095b682b5b2939063b9329032603221303210932121303210906321303210932121303296 7 9 (-160892363325204) box5674_8_gram57 box5674_8_gram60
theorem box5674_8_gram56_checked : box5674_8_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram56_run box5674_8_gram56_left_eq box5674_8_gram56_right_eq box5674_8_gram57_checked box5674_8_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
