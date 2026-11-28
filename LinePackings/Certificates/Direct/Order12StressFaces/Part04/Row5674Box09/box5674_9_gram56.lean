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
private def box5674_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram2_right.bind (run row5674Orientation.signs 8 0x3210a295b293913293212130321095b621303210b9322130321021303296b293))).map Grid.toRows)
private def box5674_9_gram56_run0 : Option (Grid 12) := box5674_9_gram56_run0Rows.map Grid.ofRows
private theorem box5674_9_gram56_run0_eq : (box5674_9_gram2_right.bind (run row5674Orientation.signs 8 0x3210a295b293913293212130321095b621303210b9322130321021303296b293)) = box5674_9_gram56_run0 := by decide +kernel

private def box5674_9_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram56_run0.bind (run row5674Orientation.signs 8 0x3210a295b293913293212130321095b6))).map Grid.toRows)
private def box5674_9_gram56_run8 : Option (Grid 12) := box5674_9_gram56_run8Rows.map Grid.ofRows
private theorem box5674_9_gram56_run8_eq : (box5674_9_gram56_run0.bind (run row5674Orientation.signs 8 0x3210a295b293913293212130321095b6)) = box5674_9_gram56_run8 := by decide +kernel

private theorem box5674_9_gram56_run : box5674_9_gram2_right.bind (run row5674Orientation.signs 16 0x3210a295b293913293212130321095b621303210b9322130321021303296b293) = box5674_9_gram56_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x3210a295b293913293212130321095b621303210b9322130321021303296b293 box5674_9_gram56_run0_eq (box5674_9_gram56_run8_eq)

private def box5674_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram56_run8 0 0 7 9 (-161441033371360) false).map Grid.toRows)
private def box5674_9_gram56_left : Option (Grid 12) := box5674_9_gram56_leftRows.map Grid.ofRows
private theorem box5674_9_gram56_left_eq : splitChild? row5674Orientation.signs box5674_9_gram56_run8 0 0 7 9 (-161441033371360) false = box5674_9_gram56_left := by decide +kernel

private def box5674_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram56_run8 0 0 7 9 (-161441033371360) true).map Grid.toRows)
private def box5674_9_gram56_right : Option (Grid 12) := box5674_9_gram56_rightRows.map Grid.ofRows
private theorem box5674_9_gram56_right_eq : splitChild? row5674Orientation.signs box5674_9_gram56_run8 0 0 7 9 (-161441033371360) true = box5674_9_gram56_right := by decide +kernel

private def box5674_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram56_left.bind (run row5674Orientation.signs 8 0x95b8b1849874b162b2917498b497b1848192b932b291b1849874819282b17498b497b18498748192b93282b17498b18498748192b1627498b4979874749898a7a397))).map Grid.toRows)
private def box5674_9_gram57_run0 : Option (Grid 12) := box5674_9_gram57_run0Rows.map Grid.ofRows
private theorem box5674_9_gram57_run0_eq : (box5674_9_gram56_left.bind (run row5674Orientation.signs 8 0x95b8b1849874b162b2917498b497b1848192b932b291b1849874819282b17498b497b18498748192b93282b17498b18498748192b1627498b4979874749898a7a397)) = box5674_9_gram57_run0 := by decide +kernel

private def box5674_9_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram57_run0.bind (run row5674Orientation.signs 8 0x95b8b1849874b162b2917498b497b1848192b932b291b1849874819282b17498b497b18498748192b93282b17498b1849874))).map Grid.toRows)
private def box5674_9_gram57_run8 : Option (Grid 12) := box5674_9_gram57_run8Rows.map Grid.ofRows
private theorem box5674_9_gram57_run8_eq : (box5674_9_gram57_run0.bind (run row5674Orientation.signs 8 0x95b8b1849874b162b2917498b497b1848192b932b291b1849874819282b17498b497b18498748192b93282b17498b1849874)) = box5674_9_gram57_run8 := by decide +kernel

private def box5674_9_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram57_run8.bind (run row5674Orientation.signs 8 0x95b8b1849874b162b2917498b497b1848192b932b291b1849874819282b17498b497))).map Grid.toRows)
private def box5674_9_gram57_run16 : Option (Grid 12) := box5674_9_gram57_run16Rows.map Grid.ofRows
private theorem box5674_9_gram57_run16_eq : (box5674_9_gram57_run8.bind (run row5674Orientation.signs 8 0x95b8b1849874b162b2917498b497b1848192b932b291b1849874819282b17498b497)) = box5674_9_gram57_run16 := by decide +kernel

private def box5674_9_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram57_run16.bind (run row5674Orientation.signs 8 0x95b8b1849874b162b2917498b497b1848192))).map Grid.toRows)
private def box5674_9_gram57_run24 : Option (Grid 12) := box5674_9_gram57_run24Rows.map Grid.ofRows
private theorem box5674_9_gram57_run24_eq : (box5674_9_gram57_run16.bind (run row5674Orientation.signs 8 0x95b8b1849874b162b2917498b497b1848192)) = box5674_9_gram57_run24 := by decide +kernel

private def box5674_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram57_run24.bind (run row5674Orientation.signs 1 0x95b8))).map Grid.toRows)
private def box5674_9_gram57_run32 : Option (Grid 12) := box5674_9_gram57_run32Rows.map Grid.ofRows
private theorem box5674_9_gram57_run32_eq : (box5674_9_gram57_run24.bind (run row5674Orientation.signs 1 0x95b8)) = box5674_9_gram57_run32 := by decide +kernel

private theorem box5674_9_gram57_run : box5674_9_gram56_left.bind (run row5674Orientation.signs 33 0x95b8b1849874b162b2917498b497b1848192b932b291b1849874819282b17498b497b18498748192b93282b17498b18498748192b1627498b4979874749898a7a397) = box5674_9_gram57_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0x95b8b1849874b162b2917498b497b1848192b932b291b1849874819282b17498b497b18498748192b93282b17498b18498748192b1627498b4979874749898a7a397 box5674_9_gram57_run0_eq (run_from_eq row5674Orientation.signs 8 17 0x95b8b1849874b162b2917498b497b1848192b932b291b1849874819282b17498b497b18498748192b93282b17498b1849874 box5674_9_gram57_run8_eq (run_from_eq row5674Orientation.signs 8 9 0x95b8b1849874b162b2917498b497b1848192b932b291b1849874819282b17498b497 box5674_9_gram57_run16_eq (run_from_eq row5674Orientation.signs 8 1 0x95b8b1849874b162b2917498b497b1848192 box5674_9_gram57_run24_eq (box5674_9_gram57_run32_eq))))

private def box5674_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram57_run32 0 0 1 9 (71281485864787) false).map Grid.toRows)
private def box5674_9_gram57_left : Option (Grid 12) := box5674_9_gram57_leftRows.map Grid.ofRows
private theorem box5674_9_gram57_left_eq : splitChild? row5674Orientation.signs box5674_9_gram57_run32 0 0 1 9 (71281485864787) false = box5674_9_gram57_left := by decide +kernel

private def box5674_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram57_run32 0 0 1 9 (71281485864787) true).map Grid.toRows)
private def box5674_9_gram57_right : Option (Grid 12) := box5674_9_gram57_rightRows.map Grid.ofRows
private theorem box5674_9_gram57_right_eq : splitChild? row5674Orientation.signs box5674_9_gram57_run32 0 0 1 9 (71281485864787) true = box5674_9_gram57_right := by decide +kernel

private def box5674_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram57_left.bind (run row5674Orientation.signs 4 0x321021b6b1848192))).map Grid.toRows)
private def box5674_9_gram58_run0 : Option (Grid 12) := box5674_9_gram58_run0Rows.map Grid.ofRows
private theorem box5674_9_gram58_run0_eq : (box5674_9_gram57_left.bind (run row5674Orientation.signs 4 0x321021b6b1848192)) = box5674_9_gram58_run0 := by decide +kernel

private theorem box5674_9_gram58_run : box5674_9_gram57_left.bind (run row5674Orientation.signs 4 0x321021b6b1848192) = box5674_9_gram58_run0 :=
  box5674_9_gram58_run0_eq

def box5674_9_gram58 : Tree 12 := .close 4 0x321021b6b1848192
private theorem box5674_9_gram58_checked : box5674_9_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram58_run (by decide +kernel)

private def box5674_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram57_right.bind (run row5674Orientation.signs 8 0x329692a5a2b3b3a2ba32b261a397a295b184a2b3ba938192b162b291b9219321))).map Grid.toRows)
private def box5674_9_gram59_run0 : Option (Grid 12) := box5674_9_gram59_run0Rows.map Grid.ofRows
private theorem box5674_9_gram59_run0_eq : (box5674_9_gram57_right.bind (run row5674Orientation.signs 8 0x329692a5a2b3b3a2ba32b261a397a295b184a2b3ba938192b162b291b9219321)) = box5674_9_gram59_run0 := by decide +kernel

private def box5674_9_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram59_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b3a2ba32b261a397a295))).map Grid.toRows)
private def box5674_9_gram59_run8 : Option (Grid 12) := box5674_9_gram59_run8Rows.map Grid.ofRows
private theorem box5674_9_gram59_run8_eq : (box5674_9_gram59_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b3a2ba32b261a397a295)) = box5674_9_gram59_run8 := by decide +kernel

private theorem box5674_9_gram59_run : box5674_9_gram57_right.bind (run row5674Orientation.signs 16 0x329692a5a2b3b3a2ba32b261a397a295b184a2b3ba938192b162b291b9219321) = box5674_9_gram59_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x329692a5a2b3b3a2ba32b261a397a295b184a2b3ba938192b162b291b9219321 box5674_9_gram59_run0_eq (box5674_9_gram59_run8_eq)

def box5674_9_gram59 : Tree 12 := .close 16 0x329692a5a2b3b3a2ba32b261a397a295b184a2b3ba938192b162b291b9219321
private theorem box5674_9_gram59_checked : box5674_9_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram59_run (by decide +kernel)

def box5674_9_gram57 : Tree 12 := .split 33 0x95b8b1849874b162b2917498b497b1848192b932b291b1849874819282b17498b497b18498748192b93282b17498b18498748192b1627498b4979874749898a7a397 1 9 (71281485864787) box5674_9_gram58 box5674_9_gram59
private theorem box5674_9_gram57_checked : box5674_9_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram57_run box5674_9_gram57_left_eq box5674_9_gram57_right_eq box5674_9_gram58_checked box5674_9_gram59_checked

private def box5674_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram56_right.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_9_gram60_run0 : Option (Grid 12) := box5674_9_gram60_run0Rows.map Grid.ofRows
private theorem box5674_9_gram60_run0_eq : (box5674_9_gram56_right.bind (run row5674Orientation.signs 1 0xa397)) = box5674_9_gram60_run0 := by decide +kernel

private theorem box5674_9_gram60_run : box5674_9_gram56_right.bind (run row5674Orientation.signs 1 0xa397) = box5674_9_gram60_run0 :=
  box5674_9_gram60_run0_eq

private def box5674_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram60_run0 0 0 1 9 (71281485864787) false).map Grid.toRows)
private def box5674_9_gram60_left : Option (Grid 12) := box5674_9_gram60_leftRows.map Grid.ofRows
private theorem box5674_9_gram60_left_eq : splitChild? row5674Orientation.signs box5674_9_gram60_run0 0 0 1 9 (71281485864787) false = box5674_9_gram60_left := by decide +kernel

private def box5674_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram60_run0 0 0 1 9 (71281485864787) true).map Grid.toRows)
private def box5674_9_gram60_right : Option (Grid 12) := box5674_9_gram60_rightRows.map Grid.ofRows
private theorem box5674_9_gram60_right_eq : splitChild? row5674Orientation.signs box5674_9_gram60_run0 0 0 1 9 (71281485864787) true = box5674_9_gram60_right := by decide +kernel

private def box5674_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram60_left.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a295a2b3b2a3a3b295a2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a39795b6b396a2b3ba93b293b93291329321))).map Grid.toRows)
private def box5674_9_gram61_run0 : Option (Grid 12) := box5674_9_gram61_run0Rows.map Grid.ofRows
private theorem box5674_9_gram61_run0_eq : (box5674_9_gram60_left.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a295a2b3b2a3a3b295a2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a39795b6b396a2b3ba93b293b93291329321)) = box5674_9_gram61_run0 := by decide +kernel

private def box5674_9_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram61_run0.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a295a2b3b2a3a3b295a2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a397))).map Grid.toRows)
private def box5674_9_gram61_run8 : Option (Grid 12) := box5674_9_gram61_run8Rows.map Grid.ofRows
private theorem box5674_9_gram61_run8_eq : (box5674_9_gram61_run0.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a295a2b3b2a3a3b295a2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a397)) = box5674_9_gram61_run8 := by decide +kernel

private def box5674_9_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram61_run8.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a295a2b3b2a3a3b295a2b3a2ba32a295a2b3b2a3ba93a3b295a2))).map Grid.toRows)
private def box5674_9_gram61_run16 : Option (Grid 12) := box5674_9_gram61_run16Rows.map Grid.ofRows
private theorem box5674_9_gram61_run16_eq : (box5674_9_gram61_run8.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a295a2b3b2a3a3b295a2b3a2ba32a295a2b3b2a3ba93a3b295a2)) = box5674_9_gram61_run16 := by decide +kernel

private def box5674_9_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram61_run16.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a295a2b3b2a3a3b295a2))).map Grid.toRows)
private def box5674_9_gram61_run24 : Option (Grid 12) := box5674_9_gram61_run24Rows.map Grid.ofRows
private theorem box5674_9_gram61_run24_eq : (box5674_9_gram61_run16.bind (run row5674Orientation.signs 8 0xba323296b2a592a5a295a2b3b2a3a3b295a2)) = box5674_9_gram61_run24 := by decide +kernel

private def box5674_9_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram61_run24.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_9_gram61_run32 : Option (Grid 12) := box5674_9_gram61_run32Rows.map Grid.ofRows
private theorem box5674_9_gram61_run32_eq : (box5674_9_gram61_run24.bind (run row5674Orientation.signs 1 0xba32)) = box5674_9_gram61_run32 := by decide +kernel

private theorem box5674_9_gram61_run : box5674_9_gram60_left.bind (run row5674Orientation.signs 33 0xba323296b2a592a5a295a2b3b2a3a3b295a2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a39795b6b396a2b3ba93b293b93291329321) = box5674_9_gram61_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0xba323296b2a592a5a295a2b3b2a3a3b295a2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a39795b6b396a2b3ba93b293b93291329321 box5674_9_gram61_run0_eq (run_from_eq row5674Orientation.signs 8 17 0xba323296b2a592a5a295a2b3b2a3a3b295a2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a397 box5674_9_gram61_run8_eq (run_from_eq row5674Orientation.signs 8 9 0xba323296b2a592a5a295a2b3b2a3a3b295a2b3a2ba32a295a2b3b2a3ba93a3b295a2 box5674_9_gram61_run16_eq (run_from_eq row5674Orientation.signs 8 1 0xba323296b2a592a5a295a2b3b2a3a3b295a2 box5674_9_gram61_run24_eq (box5674_9_gram61_run32_eq))))

def box5674_9_gram61 : Tree 12 := .close 33 0xba323296b2a592a5a295a2b3b2a3a3b295a2b3a2ba32a295a2b3b2a3ba93a3b295a2b3a2a295a2b3ba93a3b2b9329321a39795b6b396a2b3ba93b293b93291329321
private theorem box5674_9_gram61_checked : box5674_9_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram61_run (by decide +kernel)

private theorem box5674_9_gram62_run : box5674_9_gram60_right.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram60_right :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram60_right

private def box5674_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram60_right 0 0 3 9 (-96916327000649) false).map Grid.toRows)
private def box5674_9_gram62_left : Option (Grid 12) := box5674_9_gram62_leftRows.map Grid.ofRows
private theorem box5674_9_gram62_left_eq : splitChild? row5674Orientation.signs box5674_9_gram60_right 0 0 3 9 (-96916327000649) false = box5674_9_gram62_left := by decide +kernel

private def box5674_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram60_right 0 0 3 9 (-96916327000649) true).map Grid.toRows)
private def box5674_9_gram62_right : Option (Grid 12) := box5674_9_gram62_rightRows.map Grid.ofRows
private theorem box5674_9_gram62_right_eq : splitChild? row5674Orientation.signs box5674_9_gram60_right 0 0 3 9 (-96916327000649) true = box5674_9_gram62_right := by decide +kernel

private def box5674_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram62_left.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba93a3b295a2b932a295a2b3b2a3ba93a3b295a2b396a2b3b2a3ba93b932b396a2b3ba93))).map Grid.toRows)
private def box5674_9_gram63_run0 : Option (Grid 12) := box5674_9_gram63_run0Rows.map Grid.ofRows
private theorem box5674_9_gram63_run0_eq : (box5674_9_gram62_left.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba93a3b295a2b932a295a2b3b2a3ba93a3b295a2b396a2b3b2a3ba93b932b396a2b3ba93)) = box5674_9_gram63_run0 := by decide +kernel

private def box5674_9_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram63_run0.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba93a3b295a2b932a295a2b3b2a3ba93a3b295a2))).map Grid.toRows)
private def box5674_9_gram63_run8 : Option (Grid 12) := box5674_9_gram63_run8Rows.map Grid.ofRows
private theorem box5674_9_gram63_run8_eq : (box5674_9_gram63_run0.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba93a3b295a2b932a295a2b3b2a3ba93a3b295a2)) = box5674_9_gram63_run8 := by decide +kernel

private def box5674_9_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram63_run8.bind (run row5674Orientation.signs 6 0xb396a295a2b3b2a3ba93a3b2))).map Grid.toRows)
private def box5674_9_gram63_run16 : Option (Grid 12) := box5674_9_gram63_run16Rows.map Grid.ofRows
private theorem box5674_9_gram63_run16_eq : (box5674_9_gram63_run8.bind (run row5674Orientation.signs 6 0xb396a295a2b3b2a3ba93a3b2)) = box5674_9_gram63_run16 := by decide +kernel

private theorem box5674_9_gram63_run : box5674_9_gram62_left.bind (run row5674Orientation.signs 22 0xb396a295a2b3b2a3ba93a3b295a2b932a295a2b3b2a3ba93a3b295a2b396a2b3b2a3ba93b932b396a2b3ba93) = box5674_9_gram63_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0xb396a295a2b3b2a3ba93a3b295a2b932a295a2b3b2a3ba93a3b295a2b396a2b3b2a3ba93b932b396a2b3ba93 box5674_9_gram63_run0_eq (run_from_eq row5674Orientation.signs 8 6 0xb396a295a2b3b2a3ba93a3b295a2b932a295a2b3b2a3ba93a3b295a2 box5674_9_gram63_run8_eq (box5674_9_gram63_run16_eq))

private def box5674_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram63_run16 0 0 7 9 (-138420428953119) false).map Grid.toRows)
private def box5674_9_gram63_left : Option (Grid 12) := box5674_9_gram63_leftRows.map Grid.ofRows
private theorem box5674_9_gram63_left_eq : splitChild? row5674Orientation.signs box5674_9_gram63_run16 0 0 7 9 (-138420428953119) false = box5674_9_gram63_left := by decide +kernel

private def box5674_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram63_run16 0 0 7 9 (-138420428953119) true).map Grid.toRows)
private def box5674_9_gram63_right : Option (Grid 12) := box5674_9_gram63_rightRows.map Grid.ofRows
private theorem box5674_9_gram63_right_eq : splitChild? row5674Orientation.signs box5674_9_gram63_run16 0 0 7 9 (-138420428953119) true = box5674_9_gram63_right := by decide +kernel

private def box5674_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram63_left.bind (run row5674Orientation.signs 2 0xba32a397))).map Grid.toRows)
private def box5674_9_gram64_run0 : Option (Grid 12) := box5674_9_gram64_run0Rows.map Grid.ofRows
private theorem box5674_9_gram64_run0_eq : (box5674_9_gram63_left.bind (run row5674Orientation.signs 2 0xba32a397)) = box5674_9_gram64_run0 := by decide +kernel

private theorem box5674_9_gram64_run : box5674_9_gram63_left.bind (run row5674Orientation.signs 2 0xba32a397) = box5674_9_gram64_run0 :=
  box5674_9_gram64_run0_eq

def box5674_9_gram64 : Tree 12 := .close 2 0xba32a397
private theorem box5674_9_gram64_checked : box5674_9_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram64_run (by decide +kernel)

private def box5674_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram63_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32a397b396a295a2b3b2a3ba93a3b295a2b932))).map Grid.toRows)
private def box5674_9_gram65_run0 : Option (Grid 12) := box5674_9_gram65_run0Rows.map Grid.ofRows
private theorem box5674_9_gram65_run0_eq : (box5674_9_gram63_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3b3a2ba32a397b396a295a2b3b2a3ba93a3b295a2b932)) = box5674_9_gram65_run0 := by decide +kernel

private def box5674_9_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram65_run0.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3b3a2ba32a397))).map Grid.toRows)
private def box5674_9_gram65_run8 : Option (Grid 12) := box5674_9_gram65_run8Rows.map Grid.ofRows
private theorem box5674_9_gram65_run8_eq : (box5674_9_gram65_run0.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3b3a2ba32a397)) = box5674_9_gram65_run8 := by decide +kernel

private theorem box5674_9_gram65_run : box5674_9_gram63_right.bind (run row5674Orientation.signs 14 0x92a5a2b3b2a3b3a2ba32a397b396a295a2b3b2a3ba93a3b295a2b932) = box5674_9_gram65_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x92a5a2b3b2a3b3a2ba32a397b396a295a2b3b2a3ba93a3b295a2b932 box5674_9_gram65_run0_eq (box5674_9_gram65_run8_eq)

def box5674_9_gram65 : Tree 12 := .close 14 0x92a5a2b3b2a3b3a2ba32a397b396a295a2b3b2a3ba93a3b295a2b932
private theorem box5674_9_gram65_checked : box5674_9_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram65_run (by decide +kernel)

def box5674_9_gram63 : Tree 12 := .split 22 0xb396a295a2b3b2a3ba93a3b295a2b932a295a2b3b2a3ba93a3b295a2b396a2b3b2a3ba93b932b396a2b3ba93 7 9 (-138420428953119) box5674_9_gram64 box5674_9_gram65
private theorem box5674_9_gram63_checked : box5674_9_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram63_run box5674_9_gram63_left_eq box5674_9_gram63_right_eq box5674_9_gram64_checked box5674_9_gram65_checked

private def box5674_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram62_right.bind (run row5674Orientation.signs 7 0xba32a3973296a295ba939263b932))).map Grid.toRows)
private def box5674_9_gram66_run0 : Option (Grid 12) := box5674_9_gram66_run0Rows.map Grid.ofRows
private theorem box5674_9_gram66_run0_eq : (box5674_9_gram62_right.bind (run row5674Orientation.signs 7 0xba32a3973296a295ba939263b932)) = box5674_9_gram66_run0 := by decide +kernel

private theorem box5674_9_gram66_run : box5674_9_gram62_right.bind (run row5674Orientation.signs 7 0xba32a3973296a295ba939263b932) = box5674_9_gram66_run0 :=
  box5674_9_gram66_run0_eq

def box5674_9_gram66 : Tree 12 := .close 7 0xba32a3973296a295ba939263b932
private theorem box5674_9_gram66_checked : box5674_9_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram66_run (by decide +kernel)

def box5674_9_gram62 : Tree 12 := .split 0 0x0 3 9 (-96916327000649) box5674_9_gram63 box5674_9_gram66
private theorem box5674_9_gram62_checked : box5674_9_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram60_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram62_run box5674_9_gram62_left_eq box5674_9_gram62_right_eq box5674_9_gram63_checked box5674_9_gram66_checked

def box5674_9_gram60 : Tree 12 := .split 1 0xa397 1 9 (71281485864787) box5674_9_gram61 box5674_9_gram62
private theorem box5674_9_gram60_checked : box5674_9_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram60_run box5674_9_gram60_left_eq box5674_9_gram60_right_eq box5674_9_gram61_checked box5674_9_gram62_checked

def box5674_9_gram56 : Tree 12 := .split 16 0x3210a295b293913293212130321095b621303210b9322130321021303296b293 7 9 (-161441033371360) box5674_9_gram57 box5674_9_gram60
theorem box5674_9_gram56_checked : box5674_9_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram56_run box5674_9_gram56_left_eq box5674_9_gram56_right_eq box5674_9_gram57_checked box5674_9_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
