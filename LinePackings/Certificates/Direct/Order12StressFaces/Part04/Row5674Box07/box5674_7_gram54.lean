module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

/-! # Gram checks for row 5674 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram2_right.bind (run row5674Orientation.signs 8 0x2130321082b5b29393212130321060322130321021303296))).map Grid.toRows)
private def box5674_7_gram54_run0 : Option (Grid 12) := box5674_7_gram54_run0Rows.map Grid.ofRows
private theorem box5674_7_gram54_run0_eq : (box5674_7_gram2_right.bind (run row5674Orientation.signs 8 0x2130321082b5b29393212130321060322130321021303296)) = box5674_7_gram54_run0 := by decide +kernel

private def box5674_7_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram54_run0.bind (run row5674Orientation.signs 4 0x2130321082b5b293))).map Grid.toRows)
private def box5674_7_gram54_run8 : Option (Grid 12) := box5674_7_gram54_run8Rows.map Grid.ofRows
private theorem box5674_7_gram54_run8_eq : (box5674_7_gram54_run0.bind (run row5674Orientation.signs 4 0x2130321082b5b293)) = box5674_7_gram54_run8 := by decide +kernel

private theorem box5674_7_gram54_run : box5674_7_gram2_right.bind (run row5674Orientation.signs 12 0x2130321082b5b29393212130321060322130321021303296) = box5674_7_gram54_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x2130321082b5b29393212130321060322130321021303296 box5674_7_gram54_run0_eq (box5674_7_gram54_run8_eq)

private def box5674_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram54_run8 0 0 7 9 (-160344178163677) false).map Grid.toRows)
private def box5674_7_gram54_left : Option (Grid 12) := box5674_7_gram54_leftRows.map Grid.ofRows
private theorem box5674_7_gram54_left_eq : splitChild? row5674Orientation.signs box5674_7_gram54_run8 0 0 7 9 (-160344178163677) false = box5674_7_gram54_left := by decide +kernel

private def box5674_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram54_run8 0 0 7 9 (-160344178163677) true).map Grid.toRows)
private def box5674_7_gram54_right : Option (Grid 12) := box5674_7_gram54_rightRows.map Grid.ofRows
private theorem box5674_7_gram54_right_eq : splitChild? row5674Orientation.signs box5674_7_gram54_run8 0 0 7 9 (-160344178163677) true = box5674_7_gram54_right := by decide +kernel

private def box5674_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram54_left.bind (run row5674Orientation.signs 8 0xb031b184b162b062b497b932b2a3ba93b932a2b3b2a3a295a2b395b8ba93b932a073819298a7a397))).map Grid.toRows)
private def box5674_7_gram55_run0 : Option (Grid 12) := box5674_7_gram55_run0Rows.map Grid.ofRows
private theorem box5674_7_gram55_run0_eq : (box5674_7_gram54_left.bind (run row5674Orientation.signs 8 0xb031b184b162b062b497b932b2a3ba93b932a2b3b2a3a295a2b395b8ba93b932a073819298a7a397)) = box5674_7_gram55_run0 := by decide +kernel

private def box5674_7_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram55_run0.bind (run row5674Orientation.signs 8 0xb031b184b162b062b497b932b2a3ba93b932a2b3b2a3a295))).map Grid.toRows)
private def box5674_7_gram55_run8 : Option (Grid 12) := box5674_7_gram55_run8Rows.map Grid.ofRows
private theorem box5674_7_gram55_run8_eq : (box5674_7_gram55_run0.bind (run row5674Orientation.signs 8 0xb031b184b162b062b497b932b2a3ba93b932a2b3b2a3a295)) = box5674_7_gram55_run8 := by decide +kernel

private def box5674_7_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram55_run8.bind (run row5674Orientation.signs 4 0xb031b184b162b062))).map Grid.toRows)
private def box5674_7_gram55_run16 : Option (Grid 12) := box5674_7_gram55_run16Rows.map Grid.ofRows
private theorem box5674_7_gram55_run16_eq : (box5674_7_gram55_run8.bind (run row5674Orientation.signs 4 0xb031b184b162b062)) = box5674_7_gram55_run16 := by decide +kernel

private theorem box5674_7_gram55_run : box5674_7_gram54_left.bind (run row5674Orientation.signs 20 0xb031b184b162b062b497b932b2a3ba93b932a2b3b2a3a295a2b395b8ba93b932a073819298a7a397) = box5674_7_gram55_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0xb031b184b162b062b497b932b2a3ba93b932a2b3b2a3a295a2b395b8ba93b932a073819298a7a397 box5674_7_gram55_run0_eq (run_from_eq row5674Orientation.signs 8 4 0xb031b184b162b062b497b932b2a3ba93b932a2b3b2a3a295 box5674_7_gram55_run8_eq (box5674_7_gram55_run16_eq))

private def box5674_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram55_run16 0 0 1 9 (71912228843486) false).map Grid.toRows)
private def box5674_7_gram55_left : Option (Grid 12) := box5674_7_gram55_leftRows.map Grid.ofRows
private theorem box5674_7_gram55_left_eq : splitChild? row5674Orientation.signs box5674_7_gram55_run16 0 0 1 9 (71912228843486) false = box5674_7_gram55_left := by decide +kernel

private def box5674_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram55_run16 0 0 1 9 (71912228843486) true).map Grid.toRows)
private def box5674_7_gram55_right : Option (Grid 12) := box5674_7_gram55_rightRows.map Grid.ofRows
private theorem box5674_7_gram55_right_eq : splitChild? row5674Orientation.signs box5674_7_gram55_run16 0 0 1 9 (71912228843486) true = box5674_7_gram55_right := by decide +kernel

private def box5674_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram55_left.bind (run row5674Orientation.signs 8 0x21a3a293a3b2a1b2ba32a132b261a120a397b184a0b3ba938192b062b932b2919321))).map Grid.toRows)
private def box5674_7_gram56_run0 : Option (Grid 12) := box5674_7_gram56_run0Rows.map Grid.ofRows
private theorem box5674_7_gram56_run0_eq : (box5674_7_gram55_left.bind (run row5674Orientation.signs 8 0x21a3a293a3b2a1b2ba32a132b261a120a397b184a0b3ba938192b062b932b2919321)) = box5674_7_gram56_run0 := by decide +kernel

private def box5674_7_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram56_run0.bind (run row5674Orientation.signs 8 0x21a3a293a3b2a1b2ba32a132b261a120a397))).map Grid.toRows)
private def box5674_7_gram56_run8 : Option (Grid 12) := box5674_7_gram56_run8Rows.map Grid.ofRows
private theorem box5674_7_gram56_run8_eq : (box5674_7_gram56_run0.bind (run row5674Orientation.signs 8 0x21a3a293a3b2a1b2ba32a132b261a120a397)) = box5674_7_gram56_run8 := by decide +kernel

private def box5674_7_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram56_run8.bind (run row5674Orientation.signs 1 0x21a3))).map Grid.toRows)
private def box5674_7_gram56_run16 : Option (Grid 12) := box5674_7_gram56_run16Rows.map Grid.ofRows
private theorem box5674_7_gram56_run16_eq : (box5674_7_gram56_run8.bind (run row5674Orientation.signs 1 0x21a3)) = box5674_7_gram56_run16 := by decide +kernel

private theorem box5674_7_gram56_run : box5674_7_gram55_left.bind (run row5674Orientation.signs 17 0x21a3a293a3b2a1b2ba32a132b261a120a397b184a0b3ba938192b062b932b2919321) = box5674_7_gram56_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x21a3a293a3b2a1b2ba32a132b261a120a397b184a0b3ba938192b062b932b2919321 box5674_7_gram56_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x21a3a293a3b2a1b2ba32a132b261a120a397 box5674_7_gram56_run8_eq (box5674_7_gram56_run16_eq))

def box5674_7_gram56 : Tree 12 := .close 17 0x21a3a293a3b2a1b2ba32a132b261a120a397b184a0b3ba938192b062b932b2919321
private theorem box5674_7_gram56_checked : box5674_7_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram55_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram56_run (by decide +kernel)

private def box5674_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram55_right.bind (run row5674Orientation.signs 8 0xb2a5a2b3a3b2b3a2ba32b261a397b194a2b3ba93b162b291b9219321))).map Grid.toRows)
private def box5674_7_gram57_run0 : Option (Grid 12) := box5674_7_gram57_run0Rows.map Grid.ofRows
private theorem box5674_7_gram57_run0_eq : (box5674_7_gram55_right.bind (run row5674Orientation.signs 8 0xb2a5a2b3a3b2b3a2ba32b261a397b194a2b3ba93b162b291b9219321)) = box5674_7_gram57_run0 := by decide +kernel

private def box5674_7_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram57_run0.bind (run row5674Orientation.signs 6 0xb2a5a2b3a3b2b3a2ba32b261))).map Grid.toRows)
private def box5674_7_gram57_run8 : Option (Grid 12) := box5674_7_gram57_run8Rows.map Grid.ofRows
private theorem box5674_7_gram57_run8_eq : (box5674_7_gram57_run0.bind (run row5674Orientation.signs 6 0xb2a5a2b3a3b2b3a2ba32b261)) = box5674_7_gram57_run8 := by decide +kernel

private theorem box5674_7_gram57_run : box5674_7_gram55_right.bind (run row5674Orientation.signs 14 0xb2a5a2b3a3b2b3a2ba32b261a397b194a2b3ba93b162b291b9219321) = box5674_7_gram57_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0xb2a5a2b3a3b2b3a2ba32b261a397b194a2b3ba93b162b291b9219321 box5674_7_gram57_run0_eq (box5674_7_gram57_run8_eq)

def box5674_7_gram57 : Tree 12 := .close 14 0xb2a5a2b3a3b2b3a2ba32b261a397b194a2b3ba93b162b291b9219321
private theorem box5674_7_gram57_checked : box5674_7_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram57_run (by decide +kernel)

def box5674_7_gram55 : Tree 12 := .split 20 0xb031b184b162b062b497b932b2a3ba93b932a2b3b2a3a295a2b395b8ba93b932a073819298a7a397 1 9 (71912228843486) box5674_7_gram56 box5674_7_gram57
private theorem box5674_7_gram55_checked : box5674_7_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram54_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram55_run box5674_7_gram55_left_eq box5674_7_gram55_right_eq box5674_7_gram56_checked box5674_7_gram57_checked

private theorem box5674_7_gram58_run : box5674_7_gram54_right.bind (run row5674Orientation.signs 0 0x0) = box5674_7_gram54_right :=
  run_from_zero row5674Orientation.signs 0 box5674_7_gram54_right

private def box5674_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram54_right 0 0 1 9 (71912228843486) false).map Grid.toRows)
private def box5674_7_gram58_left : Option (Grid 12) := box5674_7_gram58_leftRows.map Grid.ofRows
private theorem box5674_7_gram58_left_eq : splitChild? row5674Orientation.signs box5674_7_gram54_right 0 0 1 9 (71912228843486) false = box5674_7_gram58_left := by decide +kernel

private def box5674_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram54_right 0 0 1 9 (71912228843486) true).map Grid.toRows)
private def box5674_7_gram58_right : Option (Grid 12) := box5674_7_gram58_rightRows.map Grid.ofRows
private theorem box5674_7_gram58_right_eq : splitChild? row5674Orientation.signs box5674_7_gram54_right 0 0 1 9 (71912228843486) true = box5674_7_gram58_right := by decide +kernel

private def box5674_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram58_left.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3b3a2ba32b396a295a2b3ba93b9329321a39795b6b396b293b93291329321))).map Grid.toRows)
private def box5674_7_gram59_run0 : Option (Grid 12) := box5674_7_gram59_run0Rows.map Grid.ofRows
private theorem box5674_7_gram59_run0_eq : (box5674_7_gram58_left.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3b3a2ba32b396a295a2b3ba93b9329321a39795b6b396b293b93291329321)) = box5674_7_gram59_run0 := by decide +kernel

private def box5674_7_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram59_run0.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3b3a2ba32b396a295a2b3ba93b932))).map Grid.toRows)
private def box5674_7_gram59_run8 : Option (Grid 12) := box5674_7_gram59_run8Rows.map Grid.ofRows
private theorem box5674_7_gram59_run8_eq : (box5674_7_gram59_run0.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a2b3b2a3b3a2ba32b396a295a2b3ba93b932)) = box5674_7_gram59_run8 := by decide +kernel

private def box5674_7_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram59_run8.bind (run row5674Orientation.signs 5 0xba323296b2a592a5a2b3))).map Grid.toRows)
private def box5674_7_gram59_run16 : Option (Grid 12) := box5674_7_gram59_run16Rows.map Grid.ofRows
private theorem box5674_7_gram59_run16_eq : (box5674_7_gram59_run8.bind (run row5674Orientation.signs 5 0xba323296b2a592a5a2b3)) = box5674_7_gram59_run16 := by decide +kernel

private theorem box5674_7_gram59_run : box5674_7_gram58_left.bind (run row5674Orientation.signs 21 0xba323296b2a592a5a2b3b2a3b3a2ba32b396a295a2b3ba93b9329321a39795b6b396b293b93291329321) = box5674_7_gram59_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0xba323296b2a592a5a2b3b2a3b3a2ba32b396a295a2b3ba93b9329321a39795b6b396b293b93291329321 box5674_7_gram59_run0_eq (run_from_eq row5674Orientation.signs 8 5 0xba323296b2a592a5a2b3b2a3b3a2ba32b396a295a2b3ba93b932 box5674_7_gram59_run8_eq (box5674_7_gram59_run16_eq))

def box5674_7_gram59 : Tree 12 := .close 21 0xba323296b2a592a5a2b3b2a3b3a2ba32b396a295a2b3ba93b9329321a39795b6b396b293b93291329321
private theorem box5674_7_gram59_checked : box5674_7_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram59_run (by decide +kernel)

private def box5674_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram58_right.bind (run row5674Orientation.signs 2 0x95b6b932))).map Grid.toRows)
private def box5674_7_gram60_run0 : Option (Grid 12) := box5674_7_gram60_run0Rows.map Grid.ofRows
private theorem box5674_7_gram60_run0_eq : (box5674_7_gram58_right.bind (run row5674Orientation.signs 2 0x95b6b932)) = box5674_7_gram60_run0 := by decide +kernel

private theorem box5674_7_gram60_run : box5674_7_gram58_right.bind (run row5674Orientation.signs 2 0x95b6b932) = box5674_7_gram60_run0 :=
  box5674_7_gram60_run0_eq

private def box5674_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram60_run0 0 0 3 9 (-97576697847667) false).map Grid.toRows)
private def box5674_7_gram60_left : Option (Grid 12) := box5674_7_gram60_leftRows.map Grid.ofRows
private theorem box5674_7_gram60_left_eq : splitChild? row5674Orientation.signs box5674_7_gram60_run0 0 0 3 9 (-97576697847667) false = box5674_7_gram60_left := by decide +kernel

private def box5674_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram60_run0 0 0 3 9 (-97576697847667) true).map Grid.toRows)
private def box5674_7_gram60_right : Option (Grid 12) := box5674_7_gram60_rightRows.map Grid.ofRows
private theorem box5674_7_gram60_right_eq : splitChild? row5674Orientation.signs box5674_7_gram60_run0 0 0 3 9 (-97576697847667) true = box5674_7_gram60_right := by decide +kernel

private def box5674_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram60_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3a3b2b3a2ba32b261b231a295b194a2b3b2a395a2b3a2b162b430b396a295a2b3ba93b062b9324091a397b396b29390634391))).map Grid.toRows)
private def box5674_7_gram61_run0 : Option (Grid 12) := box5674_7_gram61_run0Rows.map Grid.ofRows
private theorem box5674_7_gram61_run0_eq : (box5674_7_gram60_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3a3b2b3a2ba32b261b231a295b194a2b3b2a395a2b3a2b162b430b396a295a2b3ba93b062b9324091a397b396b29390634391)) = box5674_7_gram61_run0 := by decide +kernel

private def box5674_7_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram61_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3a3b2b3a2ba32b261b231a295b194a2b3b2a395a2b3a2b162b430b396a295a2b3ba93))).map Grid.toRows)
private def box5674_7_gram61_run8 : Option (Grid 12) := box5674_7_gram61_run8Rows.map Grid.ofRows
private theorem box5674_7_gram61_run8_eq : (box5674_7_gram61_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3a3b2b3a2ba32b261b231a295b194a2b3b2a395a2b3a2b162b430b396a295a2b3ba93)) = box5674_7_gram61_run8 := by decide +kernel

private def box5674_7_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram61_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3a3b2b3a2ba32b261b231a295b194a2b3b2a3))).map Grid.toRows)
private def box5674_7_gram61_run16 : Option (Grid 12) := box5674_7_gram61_run16Rows.map Grid.ofRows
private theorem box5674_7_gram61_run16_eq : (box5674_7_gram61_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3a3b2b3a2ba32b261b231a295b194a2b3b2a3)) = box5674_7_gram61_run16 := by decide +kernel

private def box5674_7_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram61_run16.bind (run row5674Orientation.signs 4 0x329692a5a2b3a3b2))).map Grid.toRows)
private def box5674_7_gram61_run24 : Option (Grid 12) := box5674_7_gram61_run24Rows.map Grid.ofRows
private theorem box5674_7_gram61_run24_eq : (box5674_7_gram61_run16.bind (run row5674Orientation.signs 4 0x329692a5a2b3a3b2)) = box5674_7_gram61_run24 := by decide +kernel

private theorem box5674_7_gram61_run : box5674_7_gram60_left.bind (run row5674Orientation.signs 28 0x329692a5a2b3a3b2b3a2ba32b261b231a295b194a2b3b2a395a2b3a2b162b430b396a295a2b3ba93b062b9324091a397b396b29390634391) = box5674_7_gram61_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0x329692a5a2b3a3b2b3a2ba32b261b231a295b194a2b3b2a395a2b3a2b162b430b396a295a2b3ba93b062b9324091a397b396b29390634391 box5674_7_gram61_run0_eq (run_from_eq row5674Orientation.signs 8 12 0x329692a5a2b3a3b2b3a2ba32b261b231a295b194a2b3b2a395a2b3a2b162b430b396a295a2b3ba93 box5674_7_gram61_run8_eq (run_from_eq row5674Orientation.signs 8 4 0x329692a5a2b3a3b2b3a2ba32b261b231a295b194a2b3b2a3 box5674_7_gram61_run16_eq (box5674_7_gram61_run24_eq)))

def box5674_7_gram61 : Tree 12 := .close 28 0x329692a5a2b3a3b2b3a2ba32b261b231a295b194a2b3b2a395a2b3a2b162b430b396a295a2b3ba93b062b9324091a397b396b29390634391
private theorem box5674_7_gram61_checked : box5674_7_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram60_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram61_run (by decide +kernel)

private def box5674_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram60_right.bind (run row5674Orientation.signs 8 0xba32a3973296a295ba93b2939263b932))).map Grid.toRows)
private def box5674_7_gram62_run0 : Option (Grid 12) := box5674_7_gram62_run0Rows.map Grid.ofRows
private theorem box5674_7_gram62_run0_eq : (box5674_7_gram60_right.bind (run row5674Orientation.signs 8 0xba32a3973296a295ba93b2939263b932)) = box5674_7_gram62_run0 := by decide +kernel

private theorem box5674_7_gram62_run : box5674_7_gram60_right.bind (run row5674Orientation.signs 8 0xba32a3973296a295ba93b2939263b932) = box5674_7_gram62_run0 :=
  box5674_7_gram62_run0_eq

def box5674_7_gram62 : Tree 12 := .close 8 0xba32a3973296a295ba93b2939263b932
private theorem box5674_7_gram62_checked : box5674_7_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram62_run (by decide +kernel)

def box5674_7_gram60 : Tree 12 := .split 2 0x95b6b932 3 9 (-97576697847667) box5674_7_gram61 box5674_7_gram62
private theorem box5674_7_gram60_checked : box5674_7_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram58_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram60_run box5674_7_gram60_left_eq box5674_7_gram60_right_eq box5674_7_gram61_checked box5674_7_gram62_checked

def box5674_7_gram58 : Tree 12 := .split 0 0x0 1 9 (71912228843486) box5674_7_gram59 box5674_7_gram60
private theorem box5674_7_gram58_checked : box5674_7_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram54_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram58_run box5674_7_gram58_left_eq box5674_7_gram58_right_eq box5674_7_gram59_checked box5674_7_gram60_checked

def box5674_7_gram54 : Tree 12 := .split 12 0x2130321082b5b29393212130321060322130321021303296 7 9 (-160344178163677) box5674_7_gram55 box5674_7_gram58
theorem box5674_7_gram54_checked : box5674_7_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram54_run box5674_7_gram54_left_eq box5674_7_gram54_right_eq box5674_7_gram55_checked box5674_7_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
