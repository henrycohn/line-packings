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
private def box5674_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram2_right.bind (run row5674Orientation.signs 8 0xb29393629132603221303210213032109321213032102130321021303296))).map Grid.toRows)
private def box5674_10_gram54_run0 : Option (Grid 12) := box5674_10_gram54_run0Rows.map Grid.ofRows
private theorem box5674_10_gram54_run0_eq : (box5674_10_gram2_right.bind (run row5674Orientation.signs 8 0xb29393629132603221303210213032109321213032102130321021303296)) = box5674_10_gram54_run0 := by decide +kernel

private def box5674_10_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram54_run0.bind (run row5674Orientation.signs 7 0xb293936291326032213032102130))).map Grid.toRows)
private def box5674_10_gram54_run8 : Option (Grid 12) := box5674_10_gram54_run8Rows.map Grid.ofRows
private theorem box5674_10_gram54_run8_eq : (box5674_10_gram54_run0.bind (run row5674Orientation.signs 7 0xb293936291326032213032102130)) = box5674_10_gram54_run8 := by decide +kernel

private theorem box5674_10_gram54_run : box5674_10_gram2_right.bind (run row5674Orientation.signs 15 0xb29393629132603221303210213032109321213032102130321021303296) = box5674_10_gram54_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0xb29393629132603221303210213032109321213032102130321021303296 box5674_10_gram54_run0_eq (box5674_10_gram54_run8_eq)

private def box5674_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram54_run8 0 0 7 9 (-161990188302143) false).map Grid.toRows)
private def box5674_10_gram54_left : Option (Grid 12) := box5674_10_gram54_leftRows.map Grid.ofRows
private theorem box5674_10_gram54_left_eq : splitChild? row5674Orientation.signs box5674_10_gram54_run8 0 0 7 9 (-161990188302143) false = box5674_10_gram54_left := by decide +kernel

private def box5674_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram54_run8 0 0 7 9 (-161990188302143) true).map Grid.toRows)
private def box5674_10_gram54_right : Option (Grid 12) := box5674_10_gram54_rightRows.map Grid.ofRows
private theorem box5674_10_gram54_right_eq : splitChild? row5674Orientation.signs box5674_10_gram54_run8 0 0 7 9 (-161990188302143) true = box5674_10_gram54_right := by decide +kernel

private def box5674_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram54_left.bind (run row5674Orientation.signs 8 0xb18498748192b162b29195b87498b4979874b932b2917498b1849874819282b17498b18498747498b49798748192b162b932749898747498987474989874749898a7a397))).map Grid.toRows)
private def box5674_10_gram55_run0 : Option (Grid 12) := box5674_10_gram55_run0Rows.map Grid.ofRows
private theorem box5674_10_gram55_run0_eq : (box5674_10_gram54_left.bind (run row5674Orientation.signs 8 0xb18498748192b162b29195b87498b4979874b932b2917498b1849874819282b17498b18498747498b49798748192b162b932749898747498987474989874749898a7a397)) = box5674_10_gram55_run0 := by decide +kernel

private def box5674_10_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram55_run0.bind (run row5674Orientation.signs 8 0xb18498748192b162b29195b87498b4979874b932b2917498b1849874819282b17498b18498747498b49798748192b162b9327498))).map Grid.toRows)
private def box5674_10_gram55_run8 : Option (Grid 12) := box5674_10_gram55_run8Rows.map Grid.ofRows
private theorem box5674_10_gram55_run8_eq : (box5674_10_gram55_run0.bind (run row5674Orientation.signs 8 0xb18498748192b162b29195b87498b4979874b932b2917498b1849874819282b17498b18498747498b49798748192b162b9327498)) = box5674_10_gram55_run8 := by decide +kernel

private def box5674_10_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram55_run8.bind (run row5674Orientation.signs 8 0xb18498748192b162b29195b87498b4979874b932b2917498b1849874819282b17498b184))).map Grid.toRows)
private def box5674_10_gram55_run16 : Option (Grid 12) := box5674_10_gram55_run16Rows.map Grid.ofRows
private theorem box5674_10_gram55_run16_eq : (box5674_10_gram55_run8.bind (run row5674Orientation.signs 8 0xb18498748192b162b29195b87498b4979874b932b2917498b1849874819282b17498b184)) = box5674_10_gram55_run16 := by decide +kernel

private def box5674_10_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram55_run16.bind (run row5674Orientation.signs 8 0xb18498748192b162b29195b87498b4979874b932))).map Grid.toRows)
private def box5674_10_gram55_run24 : Option (Grid 12) := box5674_10_gram55_run24Rows.map Grid.ofRows
private theorem box5674_10_gram55_run24_eq : (box5674_10_gram55_run16.bind (run row5674Orientation.signs 8 0xb18498748192b162b29195b87498b4979874b932)) = box5674_10_gram55_run24 := by decide +kernel

private def box5674_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram55_run24.bind (run row5674Orientation.signs 2 0xb1849874))).map Grid.toRows)
private def box5674_10_gram55_run32 : Option (Grid 12) := box5674_10_gram55_run32Rows.map Grid.ofRows
private theorem box5674_10_gram55_run32_eq : (box5674_10_gram55_run24.bind (run row5674Orientation.signs 2 0xb1849874)) = box5674_10_gram55_run32 := by decide +kernel

private theorem box5674_10_gram55_run : box5674_10_gram54_left.bind (run row5674Orientation.signs 34 0xb18498748192b162b29195b87498b4979874b932b2917498b1849874819282b17498b18498747498b49798748192b162b932749898747498987474989874749898a7a397) = box5674_10_gram55_run32 :=
  run_from_eq row5674Orientation.signs 8 26 0xb18498748192b162b29195b87498b4979874b932b2917498b1849874819282b17498b18498747498b49798748192b162b932749898747498987474989874749898a7a397 box5674_10_gram55_run0_eq (run_from_eq row5674Orientation.signs 8 18 0xb18498748192b162b29195b87498b4979874b932b2917498b1849874819282b17498b18498747498b49798748192b162b9327498 box5674_10_gram55_run8_eq (run_from_eq row5674Orientation.signs 8 10 0xb18498748192b162b29195b87498b4979874b932b2917498b1849874819282b17498b184 box5674_10_gram55_run16_eq (run_from_eq row5674Orientation.signs 8 2 0xb18498748192b162b29195b87498b4979874b932 box5674_10_gram55_run24_eq (box5674_10_gram55_run32_eq))))

private def box5674_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram55_run32 0 0 1 9 (70981238046636) false).map Grid.toRows)
private def box5674_10_gram55_left : Option (Grid 12) := box5674_10_gram55_leftRows.map Grid.ofRows
private theorem box5674_10_gram55_left_eq : splitChild? row5674Orientation.signs box5674_10_gram55_run32 0 0 1 9 (70981238046636) false = box5674_10_gram55_left := by decide +kernel

private def box5674_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram55_run32 0 0 1 9 (70981238046636) true).map Grid.toRows)
private def box5674_10_gram55_right : Option (Grid 12) := box5674_10_gram55_rightRows.map Grid.ofRows
private theorem box5674_10_gram55_right_eq : splitChild? row5674Orientation.signs box5674_10_gram55_run32 0 0 1 9 (70981238046636) true = box5674_10_gram55_right := by decide +kernel

private def box5674_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram55_left.bind (run row5674Orientation.signs 4 0x321021b6b1848192))).map Grid.toRows)
private def box5674_10_gram56_run0 : Option (Grid 12) := box5674_10_gram56_run0Rows.map Grid.ofRows
private theorem box5674_10_gram56_run0_eq : (box5674_10_gram55_left.bind (run row5674Orientation.signs 4 0x321021b6b1848192)) = box5674_10_gram56_run0 := by decide +kernel

private theorem box5674_10_gram56_run : box5674_10_gram55_left.bind (run row5674Orientation.signs 4 0x321021b6b1848192) = box5674_10_gram56_run0 :=
  box5674_10_gram56_run0_eq

def box5674_10_gram56 : Tree 12 := .close 4 0x321021b6b1848192
private theorem box5674_10_gram56_checked : box5674_10_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram55_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram56_run (by decide +kernel)

private def box5674_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram55_right.bind (run row5674Orientation.signs 8 0x329692a5a2b3b3a2ba32b261a295b184a2b3ba938192b162b291b921))).map Grid.toRows)
private def box5674_10_gram57_run0 : Option (Grid 12) := box5674_10_gram57_run0Rows.map Grid.ofRows
private theorem box5674_10_gram57_run0_eq : (box5674_10_gram55_right.bind (run row5674Orientation.signs 8 0x329692a5a2b3b3a2ba32b261a295b184a2b3ba938192b162b291b921)) = box5674_10_gram57_run0 := by decide +kernel

private def box5674_10_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram57_run0.bind (run row5674Orientation.signs 6 0x329692a5a2b3b3a2ba32b261))).map Grid.toRows)
private def box5674_10_gram57_run8 : Option (Grid 12) := box5674_10_gram57_run8Rows.map Grid.ofRows
private theorem box5674_10_gram57_run8_eq : (box5674_10_gram57_run0.bind (run row5674Orientation.signs 6 0x329692a5a2b3b3a2ba32b261)) = box5674_10_gram57_run8 := by decide +kernel

private theorem box5674_10_gram57_run : box5674_10_gram55_right.bind (run row5674Orientation.signs 14 0x329692a5a2b3b3a2ba32b261a295b184a2b3ba938192b162b291b921) = box5674_10_gram57_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x329692a5a2b3b3a2ba32b261a295b184a2b3ba938192b162b291b921 box5674_10_gram57_run0_eq (box5674_10_gram57_run8_eq)

def box5674_10_gram57 : Tree 12 := .close 14 0x329692a5a2b3b3a2ba32b261a295b184a2b3ba938192b162b291b921
private theorem box5674_10_gram57_checked : box5674_10_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram57_run (by decide +kernel)

def box5674_10_gram55 : Tree 12 := .split 34 0xb18498748192b162b29195b87498b4979874b932b2917498b1849874819282b17498b18498747498b49798748192b162b932749898747498987474989874749898a7a397 1 9 (70981238046636) box5674_10_gram56 box5674_10_gram57
private theorem box5674_10_gram55_checked : box5674_10_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram55_run box5674_10_gram55_left_eq box5674_10_gram55_right_eq box5674_10_gram56_checked box5674_10_gram57_checked

private theorem box5674_10_gram58_run : box5674_10_gram54_right.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram54_right :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram54_right

private def box5674_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram54_right 0 0 1 9 (70981238046636) false).map Grid.toRows)
private def box5674_10_gram58_left : Option (Grid 12) := box5674_10_gram58_leftRows.map Grid.ofRows
private theorem box5674_10_gram58_left_eq : splitChild? row5674Orientation.signs box5674_10_gram54_right 0 0 1 9 (70981238046636) false = box5674_10_gram58_left := by decide +kernel

private def box5674_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram54_right 0 0 1 9 (70981238046636) true).map Grid.toRows)
private def box5674_10_gram58_right : Option (Grid 12) := box5674_10_gram58_rightRows.map Grid.ofRows
private theorem box5674_10_gram58_right_eq : splitChild? row5674Orientation.signs box5674_10_gram54_right 0 0 1 9 (70981238046636) true = box5674_10_gram58_right := by decide +kernel

private def box5674_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram58_left.bind (run row5674Orientation.signs 8 0xb194b162b952b93291326132b47021303296b2a592a5a2b3b2a3b793ba32a3b2b3a27490b396a295a2b3ba939063b062b9324031a39795b6b396b293b93243919321))).map Grid.toRows)
private def box5674_10_gram59_run0 : Option (Grid 12) := box5674_10_gram59_run0Rows.map Grid.ofRows
private theorem box5674_10_gram59_run0_eq : (box5674_10_gram58_left.bind (run row5674Orientation.signs 8 0xb194b162b952b93291326132b47021303296b2a592a5a2b3b2a3b793ba32a3b2b3a27490b396a295a2b3ba939063b062b9324031a39795b6b396b293b93243919321)) = box5674_10_gram59_run0 := by decide +kernel

private def box5674_10_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram59_run0.bind (run row5674Orientation.signs 8 0xb194b162b952b93291326132b47021303296b2a592a5a2b3b2a3b793ba32a3b2b3a27490b396a295a2b3ba939063b062b932))).map Grid.toRows)
private def box5674_10_gram59_run8 : Option (Grid 12) := box5674_10_gram59_run8Rows.map Grid.ofRows
private theorem box5674_10_gram59_run8_eq : (box5674_10_gram59_run0.bind (run row5674Orientation.signs 8 0xb194b162b952b93291326132b47021303296b2a592a5a2b3b2a3b793ba32a3b2b3a27490b396a295a2b3ba939063b062b932)) = box5674_10_gram59_run8 := by decide +kernel

private def box5674_10_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram59_run8.bind (run row5674Orientation.signs 8 0xb194b162b952b93291326132b47021303296b2a592a5a2b3b2a3b793ba32a3b2b3a2))).map Grid.toRows)
private def box5674_10_gram59_run16 : Option (Grid 12) := box5674_10_gram59_run16Rows.map Grid.ofRows
private theorem box5674_10_gram59_run16_eq : (box5674_10_gram59_run8.bind (run row5674Orientation.signs 8 0xb194b162b952b93291326132b47021303296b2a592a5a2b3b2a3b793ba32a3b2b3a2)) = box5674_10_gram59_run16 := by decide +kernel

private def box5674_10_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram59_run16.bind (run row5674Orientation.signs 8 0xb194b162b952b93291326132b47021303296))).map Grid.toRows)
private def box5674_10_gram59_run24 : Option (Grid 12) := box5674_10_gram59_run24Rows.map Grid.ofRows
private theorem box5674_10_gram59_run24_eq : (box5674_10_gram59_run16.bind (run row5674Orientation.signs 8 0xb194b162b952b93291326132b47021303296)) = box5674_10_gram59_run24 := by decide +kernel

private def box5674_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram59_run24.bind (run row5674Orientation.signs 1 0xb194))).map Grid.toRows)
private def box5674_10_gram59_run32 : Option (Grid 12) := box5674_10_gram59_run32Rows.map Grid.ofRows
private theorem box5674_10_gram59_run32_eq : (box5674_10_gram59_run24.bind (run row5674Orientation.signs 1 0xb194)) = box5674_10_gram59_run32 := by decide +kernel

private theorem box5674_10_gram59_run : box5674_10_gram58_left.bind (run row5674Orientation.signs 33 0xb194b162b952b93291326132b47021303296b2a592a5a2b3b2a3b793ba32a3b2b3a27490b396a295a2b3ba939063b062b9324031a39795b6b396b293b93243919321) = box5674_10_gram59_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0xb194b162b952b93291326132b47021303296b2a592a5a2b3b2a3b793ba32a3b2b3a27490b396a295a2b3ba939063b062b9324031a39795b6b396b293b93243919321 box5674_10_gram59_run0_eq (run_from_eq row5674Orientation.signs 8 17 0xb194b162b952b93291326132b47021303296b2a592a5a2b3b2a3b793ba32a3b2b3a27490b396a295a2b3ba939063b062b932 box5674_10_gram59_run8_eq (run_from_eq row5674Orientation.signs 8 9 0xb194b162b952b93291326132b47021303296b2a592a5a2b3b2a3b793ba32a3b2b3a2 box5674_10_gram59_run16_eq (run_from_eq row5674Orientation.signs 8 1 0xb194b162b952b93291326132b47021303296 box5674_10_gram59_run24_eq (box5674_10_gram59_run32_eq))))

def box5674_10_gram59 : Tree 12 := .close 33 0xb194b162b952b93291326132b47021303296b2a592a5a2b3b2a3b793ba32a3b2b3a27490b396a295a2b3ba939063b062b9324031a39795b6b396b293b93243919321
private theorem box5674_10_gram59_checked : box5674_10_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram59_run (by decide +kernel)

private theorem box5674_10_gram60_run : box5674_10_gram58_right.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram58_right :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram58_right

private def box5674_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram58_right 0 0 3 9 (-96819333192554) false).map Grid.toRows)
private def box5674_10_gram60_left : Option (Grid 12) := box5674_10_gram60_leftRows.map Grid.ofRows
private theorem box5674_10_gram60_left_eq : splitChild? row5674Orientation.signs box5674_10_gram58_right 0 0 3 9 (-96819333192554) false = box5674_10_gram60_left := by decide +kernel

private def box5674_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram58_right 0 0 3 9 (-96819333192554) true).map Grid.toRows)
private def box5674_10_gram60_right : Option (Grid 12) := box5674_10_gram60_rightRows.map Grid.ofRows
private theorem box5674_10_gram60_right_eq : splitChild? row5674Orientation.signs box5674_10_gram58_right 0 0 3 9 (-96819333192554) true = box5674_10_gram60_right := by decide +kernel

private def box5674_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram60_left.bind (run row5674Orientation.signs 8 0xa2b3ba93a3b2a2b3ba93b396a295b932a39795b6b293b932))).map Grid.toRows)
private def box5674_10_gram61_run0 : Option (Grid 12) := box5674_10_gram61_run0Rows.map Grid.ofRows
private theorem box5674_10_gram61_run0_eq : (box5674_10_gram60_left.bind (run row5674Orientation.signs 8 0xa2b3ba93a3b2a2b3ba93b396a295b932a39795b6b293b932)) = box5674_10_gram61_run0 := by decide +kernel

private def box5674_10_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram61_run0.bind (run row5674Orientation.signs 4 0xa2b3ba93a3b2a2b3))).map Grid.toRows)
private def box5674_10_gram61_run8 : Option (Grid 12) := box5674_10_gram61_run8Rows.map Grid.ofRows
private theorem box5674_10_gram61_run8_eq : (box5674_10_gram61_run0.bind (run row5674Orientation.signs 4 0xa2b3ba93a3b2a2b3)) = box5674_10_gram61_run8 := by decide +kernel

private theorem box5674_10_gram61_run : box5674_10_gram60_left.bind (run row5674Orientation.signs 12 0xa2b3ba93a3b2a2b3ba93b396a295b932a39795b6b293b932) = box5674_10_gram61_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0xa2b3ba93a3b2a2b3ba93b396a295b932a39795b6b293b932 box5674_10_gram61_run0_eq (box5674_10_gram61_run8_eq)

private def box5674_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram61_run8 0 0 7 9 (-139059443395828) false).map Grid.toRows)
private def box5674_10_gram61_left : Option (Grid 12) := box5674_10_gram61_leftRows.map Grid.ofRows
private theorem box5674_10_gram61_left_eq : splitChild? row5674Orientation.signs box5674_10_gram61_run8 0 0 7 9 (-139059443395828) false = box5674_10_gram61_left := by decide +kernel

private def box5674_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram61_run8 0 0 7 9 (-139059443395828) true).map Grid.toRows)
private def box5674_10_gram61_right : Option (Grid 12) := box5674_10_gram61_rightRows.map Grid.ofRows
private theorem box5674_10_gram61_right_eq : splitChild? row5674Orientation.signs box5674_10_gram61_run8 0 0 7 9 (-139059443395828) true = box5674_10_gram61_right := by decide +kernel

private def box5674_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram61_left.bind (run row5674Orientation.signs 2 0xba32a397))).map Grid.toRows)
private def box5674_10_gram62_run0 : Option (Grid 12) := box5674_10_gram62_run0Rows.map Grid.ofRows
private theorem box5674_10_gram62_run0_eq : (box5674_10_gram61_left.bind (run row5674Orientation.signs 2 0xba32a397)) = box5674_10_gram62_run0 := by decide +kernel

private theorem box5674_10_gram62_run : box5674_10_gram61_left.bind (run row5674Orientation.signs 2 0xba32a397) = box5674_10_gram62_run0 :=
  box5674_10_gram62_run0_eq

def box5674_10_gram62 : Tree 12 := .close 2 0xba32a397
private theorem box5674_10_gram62_checked : box5674_10_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram61_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram62_run (by decide +kernel)

private def box5674_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram61_right.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3b3a2ba32a397))).map Grid.toRows)
private def box5674_10_gram63_run0 : Option (Grid 12) := box5674_10_gram63_run0Rows.map Grid.ofRows
private theorem box5674_10_gram63_run0_eq : (box5674_10_gram61_right.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3b3a2ba32a397)) = box5674_10_gram63_run0 := by decide +kernel

private theorem box5674_10_gram63_run : box5674_10_gram61_right.bind (run row5674Orientation.signs 6 0x92a5a2b3b2a3b3a2ba32a397) = box5674_10_gram63_run0 :=
  box5674_10_gram63_run0_eq

def box5674_10_gram63 : Tree 12 := .close 6 0x92a5a2b3b2a3b3a2ba32a397
private theorem box5674_10_gram63_checked : box5674_10_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram63_run (by decide +kernel)

def box5674_10_gram61 : Tree 12 := .split 12 0xa2b3ba93a3b2a2b3ba93b396a295b932a39795b6b293b932 7 9 (-139059443395828) box5674_10_gram62 box5674_10_gram63
private theorem box5674_10_gram61_checked : box5674_10_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram61_run box5674_10_gram61_left_eq box5674_10_gram61_right_eq box5674_10_gram62_checked box5674_10_gram63_checked

private def box5674_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram60_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3ba93b2939263b932))).map Grid.toRows)
private def box5674_10_gram64_run0 : Option (Grid 12) := box5674_10_gram64_run0Rows.map Grid.ofRows
private theorem box5674_10_gram64_run0_eq : (box5674_10_gram60_right.bind (run row5674Orientation.signs 8 0xba32a3973296a29595b3ba93b2939263b932)) = box5674_10_gram64_run0 := by decide +kernel

private def box5674_10_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram64_run0.bind (run row5674Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5674_10_gram64_run8 : Option (Grid 12) := box5674_10_gram64_run8Rows.map Grid.ofRows
private theorem box5674_10_gram64_run8_eq : (box5674_10_gram64_run0.bind (run row5674Orientation.signs 1 0xba32)) = box5674_10_gram64_run8 := by decide +kernel

private theorem box5674_10_gram64_run : box5674_10_gram60_right.bind (run row5674Orientation.signs 9 0xba32a3973296a29595b3ba93b2939263b932) = box5674_10_gram64_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xba32a3973296a29595b3ba93b2939263b932 box5674_10_gram64_run0_eq (box5674_10_gram64_run8_eq)

def box5674_10_gram64 : Tree 12 := .close 9 0xba32a3973296a29595b3ba93b2939263b932
private theorem box5674_10_gram64_checked : box5674_10_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram64_run (by decide +kernel)

def box5674_10_gram60 : Tree 12 := .split 0 0x0 3 9 (-96819333192554) box5674_10_gram61 box5674_10_gram64
private theorem box5674_10_gram60_checked : box5674_10_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram58_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram60_run box5674_10_gram60_left_eq box5674_10_gram60_right_eq box5674_10_gram61_checked box5674_10_gram64_checked

def box5674_10_gram58 : Tree 12 := .split 0 0x0 1 9 (70981238046636) box5674_10_gram59 box5674_10_gram60
private theorem box5674_10_gram58_checked : box5674_10_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram58_run box5674_10_gram58_left_eq box5674_10_gram58_right_eq box5674_10_gram59_checked box5674_10_gram60_checked

def box5674_10_gram54 : Tree 12 := .split 15 0xb29393629132603221303210213032109321213032102130321021303296 7 9 (-161990188302143) box5674_10_gram55 box5674_10_gram58
theorem box5674_10_gram54_checked : box5674_10_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram54_run box5674_10_gram54_left_eq box5674_10_gram54_right_eq box5674_10_gram55_checked box5674_10_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
