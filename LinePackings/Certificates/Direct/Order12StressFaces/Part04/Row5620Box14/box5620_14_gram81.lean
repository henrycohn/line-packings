module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_14_gram81_run : box5620_14_gram80_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram80_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram80_left

private def box5620_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram80_left 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5620_14_gram81_left : Option (Grid 12) := box5620_14_gram81_leftRows.map Grid.ofRows
private theorem box5620_14_gram81_left_eq : splitChild? row5620Orientation.signs box5620_14_gram80_left 0 0 3 9 (-149939572190111) false = box5620_14_gram81_left := by decide +kernel

private def box5620_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram80_left 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5620_14_gram81_right : Option (Grid 12) := box5620_14_gram81_rightRows.map Grid.ofRows
private theorem box5620_14_gram81_right_eq : splitChild? row5620Orientation.signs box5620_14_gram80_left 0 0 3 9 (-149939572190111) true = box5620_14_gram81_right := by decide +kernel

private def box5620_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram81_left.bind (run row5620Orientation.signs 6 0x926121907163769390639031))).map Grid.toRows)
private def box5620_14_gram82_run0 : Option (Grid 12) := box5620_14_gram82_run0Rows.map Grid.ofRows
private theorem box5620_14_gram82_run0_eq : (box5620_14_gram81_left.bind (run row5620Orientation.signs 6 0x926121907163769390639031)) = box5620_14_gram82_run0 := by decide +kernel

private theorem box5620_14_gram82_run : box5620_14_gram81_left.bind (run row5620Orientation.signs 6 0x926121907163769390639031) = box5620_14_gram82_run0 :=
  box5620_14_gram82_run0_eq

private def box5620_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram82_run0 0 0 7 9 (-130338333218346) false).map Grid.toRows)
private def box5620_14_gram82_left : Option (Grid 12) := box5620_14_gram82_leftRows.map Grid.ofRows
private theorem box5620_14_gram82_left_eq : splitChild? row5620Orientation.signs box5620_14_gram82_run0 0 0 7 9 (-130338333218346) false = box5620_14_gram82_left := by decide +kernel

private def box5620_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram82_run0 0 0 7 9 (-130338333218346) true).map Grid.toRows)
private def box5620_14_gram82_right : Option (Grid 12) := box5620_14_gram82_rightRows.map Grid.ofRows
private theorem box5620_14_gram82_right_eq : splitChild? row5620Orientation.signs box5620_14_gram82_run0 0 0 7 9 (-130338333218346) true = box5620_14_gram82_right := by decide +kernel

private def box5620_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram82_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a291a193a173a063a697a397))).map Grid.toRows)
private def box5620_14_gram83_run0 : Option (Grid 12) := box5620_14_gram83_run0Rows.map Grid.ofRows
private theorem box5620_14_gram83_run0_eq : (box5620_14_gram82_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a291a193a173a063a697a397)) = box5620_14_gram83_run0 := by decide +kernel

private def box5620_14_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram83_run0.bind (run row5620Orientation.signs 2 0xa29595a2))).map Grid.toRows)
private def box5620_14_gram83_run8 : Option (Grid 12) := box5620_14_gram83_run8Rows.map Grid.ofRows
private theorem box5620_14_gram83_run8_eq : (box5620_14_gram83_run0.bind (run row5620Orientation.signs 2 0xa29595a2)) = box5620_14_gram83_run8 := by decide +kernel

private theorem box5620_14_gram83_run : box5620_14_gram82_left.bind (run row5620Orientation.signs 10 0xa29595a2a29595a2a291a193a173a063a697a397) = box5620_14_gram83_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0xa29595a2a29595a2a291a193a173a063a697a397 box5620_14_gram83_run0_eq (box5620_14_gram83_run8_eq)

private def box5620_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram83_run8 0 0 1 9 (38839610863650) false).map Grid.toRows)
private def box5620_14_gram83_left : Option (Grid 12) := box5620_14_gram83_leftRows.map Grid.ofRows
private theorem box5620_14_gram83_left_eq : splitChild? row5620Orientation.signs box5620_14_gram83_run8 0 0 1 9 (38839610863650) false = box5620_14_gram83_left := by decide +kernel

private def box5620_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram83_run8 0 0 1 9 (38839610863650) true).map Grid.toRows)
private def box5620_14_gram83_right : Option (Grid 12) := box5620_14_gram83_rightRows.map Grid.ofRows
private theorem box5620_14_gram83_right_eq : splitChild? row5620Orientation.signs box5620_14_gram83_run8 0 0 1 9 (38839610863650) true = box5620_14_gram83_right := by decide +kernel

private def box5620_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram83_left.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a297329772a5a295729395a2a132a29192613261759021903210a29595a250a2a132a291926132619041403121903210a29595a24391a291926190312190))).map Grid.toRows)
private def box5620_14_gram84_run0 : Option (Grid 12) := box5620_14_gram84_run0Rows.map Grid.ofRows
private theorem box5620_14_gram84_run0_eq : (box5620_14_gram83_left.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a297329772a5a295729395a2a132a29192613261759021903210a29595a250a2a132a291926132619041403121903210a29595a24391a291926190312190)) = box5620_14_gram84_run0 := by decide +kernel

private def box5620_14_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram84_run0.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a297329772a5a295729395a2a132a29192613261759021903210a29595a250a2a132a29192613261904140312190))).map Grid.toRows)
private def box5620_14_gram84_run8 : Option (Grid 12) := box5620_14_gram84_run8Rows.map Grid.ofRows
private theorem box5620_14_gram84_run8_eq : (box5620_14_gram84_run0.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a297329772a5a295729395a2a132a29192613261759021903210a29595a250a2a132a29192613261904140312190)) = box5620_14_gram84_run8 := by decide +kernel

private def box5620_14_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram84_run8.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a297329772a5a295729395a2a132a29192613261759021903210a29595a2))).map Grid.toRows)
private def box5620_14_gram84_run16 : Option (Grid 12) := box5620_14_gram84_run16Rows.map Grid.ofRows
private theorem box5620_14_gram84_run16_eq : (box5620_14_gram84_run8.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a297329772a5a295729395a2a132a29192613261759021903210a29595a2)) = box5620_14_gram84_run16 := by decide +kernel

private def box5620_14_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram84_run16.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a297329772a5a295729395a2a132))).map Grid.toRows)
private def box5620_14_gram84_run24 : Option (Grid 12) := box5620_14_gram84_run24Rows.map Grid.ofRows
private theorem box5620_14_gram84_run24_eq : (box5620_14_gram84_run16.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a297329772a5a295729395a2a132)) = box5620_14_gram84_run24 := by decide +kernel

private def box5620_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram84_run24.bind (run row5620Orientation.signs 5 0x92a59521213051203210))).map Grid.toRows)
private def box5620_14_gram84_run32 : Option (Grid 12) := box5620_14_gram84_run32Rows.map Grid.ofRows
private theorem box5620_14_gram84_run32_eq : (box5620_14_gram84_run24.bind (run row5620Orientation.signs 5 0x92a59521213051203210)) = box5620_14_gram84_run32 := by decide +kernel

private theorem box5620_14_gram84_run : box5620_14_gram83_left.bind (run row5620Orientation.signs 37 0x92a5952121305120321051a9a297329772a5a295729395a2a132a29192613261759021903210a29595a250a2a132a291926132619041403121903210a29595a24391a291926190312190) = box5620_14_gram84_run32 :=
  run_from_eq row5620Orientation.signs 8 29 0x92a5952121305120321051a9a297329772a5a295729395a2a132a29192613261759021903210a29595a250a2a132a291926132619041403121903210a29595a24391a291926190312190 box5620_14_gram84_run0_eq (run_from_eq row5620Orientation.signs 8 21 0x92a5952121305120321051a9a297329772a5a295729395a2a132a29192613261759021903210a29595a250a2a132a29192613261904140312190 box5620_14_gram84_run8_eq (run_from_eq row5620Orientation.signs 8 13 0x92a5952121305120321051a9a297329772a5a295729395a2a132a29192613261759021903210a29595a2 box5620_14_gram84_run16_eq (run_from_eq row5620Orientation.signs 8 5 0x92a5952121305120321051a9a297329772a5a295729395a2a132 box5620_14_gram84_run24_eq (box5620_14_gram84_run32_eq))))

def box5620_14_gram84 : Tree 12 := .close 37 0x92a5952121305120321051a9a297329772a5a295729395a2a132a29192613261759021903210a29595a250a2a132a291926132619041403121903210a29595a24391a291926190312190
private theorem box5620_14_gram84_checked : box5620_14_gram84.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram84_run (by decide +kernel)

private def box5620_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram83_right.bind (run row5620Orientation.signs 8 0x972072a992a5a295a2919261952121305120329772a5a295729395a250a2a2919261759021903210a29595a250a2a2919261219051a9a295a19395a2a29192619031))).map Grid.toRows)
private def box5620_14_gram85_run0 : Option (Grid 12) := box5620_14_gram85_run0Rows.map Grid.ofRows
private theorem box5620_14_gram85_run0_eq : (box5620_14_gram83_right.bind (run row5620Orientation.signs 8 0x972072a992a5a295a2919261952121305120329772a5a295729395a250a2a2919261759021903210a29595a250a2a2919261219051a9a295a19395a2a29192619031)) = box5620_14_gram85_run0 := by decide +kernel

private def box5620_14_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram85_run0.bind (run row5620Orientation.signs 8 0x972072a992a5a295a2919261952121305120329772a5a295729395a250a2a2919261759021903210a29595a250a2a2919261))).map Grid.toRows)
private def box5620_14_gram85_run8 : Option (Grid 12) := box5620_14_gram85_run8Rows.map Grid.ofRows
private theorem box5620_14_gram85_run8_eq : (box5620_14_gram85_run0.bind (run row5620Orientation.signs 8 0x972072a992a5a295a2919261952121305120329772a5a295729395a250a2a2919261759021903210a29595a250a2a2919261)) = box5620_14_gram85_run8 := by decide +kernel

private def box5620_14_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram85_run8.bind (run row5620Orientation.signs 8 0x972072a992a5a295a2919261952121305120329772a5a295729395a250a2a2919261))).map Grid.toRows)
private def box5620_14_gram85_run16 : Option (Grid 12) := box5620_14_gram85_run16Rows.map Grid.ofRows
private theorem box5620_14_gram85_run16_eq : (box5620_14_gram85_run8.bind (run row5620Orientation.signs 8 0x972072a992a5a295a2919261952121305120329772a5a295729395a250a2a2919261)) = box5620_14_gram85_run16 := by decide +kernel

private def box5620_14_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram85_run16.bind (run row5620Orientation.signs 8 0x972072a992a5a295a2919261952121305120))).map Grid.toRows)
private def box5620_14_gram85_run24 : Option (Grid 12) := box5620_14_gram85_run24Rows.map Grid.ofRows
private theorem box5620_14_gram85_run24_eq : (box5620_14_gram85_run16.bind (run row5620Orientation.signs 8 0x972072a992a5a295a2919261952121305120)) = box5620_14_gram85_run24 := by decide +kernel

private def box5620_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram85_run24.bind (run row5620Orientation.signs 1 0x9720))).map Grid.toRows)
private def box5620_14_gram85_run32 : Option (Grid 12) := box5620_14_gram85_run32Rows.map Grid.ofRows
private theorem box5620_14_gram85_run32_eq : (box5620_14_gram85_run24.bind (run row5620Orientation.signs 1 0x9720)) = box5620_14_gram85_run32 := by decide +kernel

private theorem box5620_14_gram85_run : box5620_14_gram83_right.bind (run row5620Orientation.signs 33 0x972072a992a5a295a2919261952121305120329772a5a295729395a250a2a2919261759021903210a29595a250a2a2919261219051a9a295a19395a2a29192619031) = box5620_14_gram85_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x972072a992a5a295a2919261952121305120329772a5a295729395a250a2a2919261759021903210a29595a250a2a2919261219051a9a295a19395a2a29192619031 box5620_14_gram85_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x972072a992a5a295a2919261952121305120329772a5a295729395a250a2a2919261759021903210a29595a250a2a2919261 box5620_14_gram85_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x972072a992a5a295a2919261952121305120329772a5a295729395a250a2a2919261 box5620_14_gram85_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x972072a992a5a295a2919261952121305120 box5620_14_gram85_run24_eq (box5620_14_gram85_run32_eq))))

def box5620_14_gram85 : Tree 12 := .close 33 0x972072a992a5a295a2919261952121305120329772a5a295729395a250a2a2919261759021903210a29595a250a2a2919261219051a9a295a19395a2a29192619031
private theorem box5620_14_gram85_checked : box5620_14_gram85.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram85_run (by decide +kernel)

def box5620_14_gram83 : Tree 12 := .split 10 0xa29595a2a29595a2a291a193a173a063a697a397 1 9 (38839610863650) box5620_14_gram84 box5620_14_gram85
private theorem box5620_14_gram83_checked : box5620_14_gram83.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram83_run box5620_14_gram83_left_eq box5620_14_gram83_right_eq box5620_14_gram84_checked box5620_14_gram85_checked

private def box5620_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram82_right.bind (run row5620Orientation.signs 8 0xa29595a2a291a173a163a063403143a9a697a397))).map Grid.toRows)
private def box5620_14_gram86_run0 : Option (Grid 12) := box5620_14_gram86_run0Rows.map Grid.ofRows
private theorem box5620_14_gram86_run0_eq : (box5620_14_gram82_right.bind (run row5620Orientation.signs 8 0xa29595a2a291a173a163a063403143a9a697a397)) = box5620_14_gram86_run0 := by decide +kernel

private def box5620_14_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram86_run0.bind (run row5620Orientation.signs 2 0xa29595a2))).map Grid.toRows)
private def box5620_14_gram86_run8 : Option (Grid 12) := box5620_14_gram86_run8Rows.map Grid.ofRows
private theorem box5620_14_gram86_run8_eq : (box5620_14_gram86_run0.bind (run row5620Orientation.signs 2 0xa29595a2)) = box5620_14_gram86_run8 := by decide +kernel

private theorem box5620_14_gram86_run : box5620_14_gram82_right.bind (run row5620Orientation.signs 10 0xa29595a2a291a173a163a063403143a9a697a397) = box5620_14_gram86_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0xa29595a2a291a173a163a063403143a9a697a397 box5620_14_gram86_run0_eq (box5620_14_gram86_run8_eq)

private def box5620_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram86_run8 0 0 1 9 (38839610863650) false).map Grid.toRows)
private def box5620_14_gram86_left : Option (Grid 12) := box5620_14_gram86_leftRows.map Grid.ofRows
private theorem box5620_14_gram86_left_eq : splitChild? row5620Orientation.signs box5620_14_gram86_run8 0 0 1 9 (38839610863650) false = box5620_14_gram86_left := by decide +kernel

private def box5620_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram86_run8 0 0 1 9 (38839610863650) true).map Grid.toRows)
private def box5620_14_gram86_right : Option (Grid 12) := box5620_14_gram86_rightRows.map Grid.ofRows
private theorem box5620_14_gram86_right_eq : splitChild? row5620Orientation.signs box5620_14_gram86_run8 0 0 1 9 (38839610863650) true = box5620_14_gram86_right := by decide +kernel

private def box5620_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram86_left.bind (run row5620Orientation.signs 8 0x72a9a2957293927395a2926121303210a297329772a5a2957293a291926175902190321095a250a2a2919261904140312190a29595a24391a291926190412190))).map Grid.toRows)
private def box5620_14_gram87_run0 : Option (Grid 12) := box5620_14_gram87_run0Rows.map Grid.ofRows
private theorem box5620_14_gram87_run0_eq : (box5620_14_gram86_left.bind (run row5620Orientation.signs 8 0x72a9a2957293927395a2926121303210a297329772a5a2957293a291926175902190321095a250a2a2919261904140312190a29595a24391a291926190412190)) = box5620_14_gram87_run0 := by decide +kernel

private def box5620_14_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram87_run0.bind (run row5620Orientation.signs 8 0x72a9a2957293927395a2926121303210a297329772a5a2957293a291926175902190321095a250a2a291926190414031))).map Grid.toRows)
private def box5620_14_gram87_run8 : Option (Grid 12) := box5620_14_gram87_run8Rows.map Grid.ofRows
private theorem box5620_14_gram87_run8_eq : (box5620_14_gram87_run0.bind (run row5620Orientation.signs 8 0x72a9a2957293927395a2926121303210a297329772a5a2957293a291926175902190321095a250a2a291926190414031)) = box5620_14_gram87_run8 := by decide +kernel

private def box5620_14_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram87_run8.bind (run row5620Orientation.signs 8 0x72a9a2957293927395a2926121303210a297329772a5a2957293a29192617590))).map Grid.toRows)
private def box5620_14_gram87_run16 : Option (Grid 12) := box5620_14_gram87_run16Rows.map Grid.ofRows
private theorem box5620_14_gram87_run16_eq : (box5620_14_gram87_run8.bind (run row5620Orientation.signs 8 0x72a9a2957293927395a2926121303210a297329772a5a2957293a29192617590)) = box5620_14_gram87_run16 := by decide +kernel

private def box5620_14_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram87_run16.bind (run row5620Orientation.signs 8 0x72a9a2957293927395a2926121303210))).map Grid.toRows)
private def box5620_14_gram87_run24 : Option (Grid 12) := box5620_14_gram87_run24Rows.map Grid.ofRows
private theorem box5620_14_gram87_run24_eq : (box5620_14_gram87_run16.bind (run row5620Orientation.signs 8 0x72a9a2957293927395a2926121303210)) = box5620_14_gram87_run24 := by decide +kernel

private theorem box5620_14_gram87_run : box5620_14_gram86_left.bind (run row5620Orientation.signs 32 0x72a9a2957293927395a2926121303210a297329772a5a2957293a291926175902190321095a250a2a2919261904140312190a29595a24391a291926190412190) = box5620_14_gram87_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0x72a9a2957293927395a2926121303210a297329772a5a2957293a291926175902190321095a250a2a2919261904140312190a29595a24391a291926190412190 box5620_14_gram87_run0_eq (run_from_eq row5620Orientation.signs 8 16 0x72a9a2957293927395a2926121303210a297329772a5a2957293a291926175902190321095a250a2a291926190414031 box5620_14_gram87_run8_eq (run_from_eq row5620Orientation.signs 8 8 0x72a9a2957293927395a2926121303210a297329772a5a2957293a29192617590 box5620_14_gram87_run16_eq (box5620_14_gram87_run24_eq)))

def box5620_14_gram87 : Tree 12 := .close 32 0x72a9a2957293927395a2926121303210a297329772a5a2957293a291926175902190321095a250a2a2919261904140312190a29595a24391a291926190412190
private theorem box5620_14_gram87_checked : box5620_14_gram87.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram87_run (by decide +kernel)

private def box5620_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram86_right.bind (run row5620Orientation.signs 8 0x9732329772a5a29572937590321095a250a2a29192612190a295a19395a2a29192619031))).map Grid.toRows)
private def box5620_14_gram88_run0 : Option (Grid 12) := box5620_14_gram88_run0Rows.map Grid.ofRows
private theorem box5620_14_gram88_run0_eq : (box5620_14_gram86_right.bind (run row5620Orientation.signs 8 0x9732329772a5a29572937590321095a250a2a29192612190a295a19395a2a29192619031)) = box5620_14_gram88_run0 := by decide +kernel

private def box5620_14_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram88_run0.bind (run row5620Orientation.signs 8 0x9732329772a5a29572937590321095a250a2a291))).map Grid.toRows)
private def box5620_14_gram88_run8 : Option (Grid 12) := box5620_14_gram88_run8Rows.map Grid.ofRows
private theorem box5620_14_gram88_run8_eq : (box5620_14_gram88_run0.bind (run row5620Orientation.signs 8 0x9732329772a5a29572937590321095a250a2a291)) = box5620_14_gram88_run8 := by decide +kernel

private def box5620_14_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram88_run8.bind (run row5620Orientation.signs 2 0x97323297))).map Grid.toRows)
private def box5620_14_gram88_run16 : Option (Grid 12) := box5620_14_gram88_run16Rows.map Grid.ofRows
private theorem box5620_14_gram88_run16_eq : (box5620_14_gram88_run8.bind (run row5620Orientation.signs 2 0x97323297)) = box5620_14_gram88_run16 := by decide +kernel

private theorem box5620_14_gram88_run : box5620_14_gram86_right.bind (run row5620Orientation.signs 18 0x9732329772a5a29572937590321095a250a2a29192612190a295a19395a2a29192619031) = box5620_14_gram88_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x9732329772a5a29572937590321095a250a2a29192612190a295a19395a2a29192619031 box5620_14_gram88_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x9732329772a5a29572937590321095a250a2a291 box5620_14_gram88_run8_eq (box5620_14_gram88_run16_eq))

def box5620_14_gram88 : Tree 12 := .close 18 0x9732329772a5a29572937590321095a250a2a29192612190a295a19395a2a29192619031
private theorem box5620_14_gram88_checked : box5620_14_gram88.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram88_run (by decide +kernel)

def box5620_14_gram86 : Tree 12 := .split 10 0xa29595a2a291a173a163a063403143a9a697a397 1 9 (38839610863650) box5620_14_gram87 box5620_14_gram88
private theorem box5620_14_gram86_checked : box5620_14_gram86.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram82_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram86_run box5620_14_gram86_left_eq box5620_14_gram86_right_eq box5620_14_gram87_checked box5620_14_gram88_checked

def box5620_14_gram82 : Tree 12 := .split 6 0x926121907163769390639031 7 9 (-130338333218346) box5620_14_gram83 box5620_14_gram86
private theorem box5620_14_gram82_checked : box5620_14_gram82.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram81_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram82_run box5620_14_gram82_left_eq box5620_14_gram82_right_eq box5620_14_gram83_checked box5620_14_gram86_checked

private def box5620_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram81_right.bind (run row5620Orientation.signs 8 0x2130321032966592926121303210329692612130321021303296))).map Grid.toRows)
private def box5620_14_gram89_run0 : Option (Grid 12) := box5620_14_gram89_run0Rows.map Grid.ofRows
private theorem box5620_14_gram89_run0_eq : (box5620_14_gram81_right.bind (run row5620Orientation.signs 8 0x2130321032966592926121303210329692612130321021303296)) = box5620_14_gram89_run0 := by decide +kernel

private def box5620_14_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram89_run0.bind (run row5620Orientation.signs 5 0x21303210329665929261))).map Grid.toRows)
private def box5620_14_gram89_run8 : Option (Grid 12) := box5620_14_gram89_run8Rows.map Grid.ofRows
private theorem box5620_14_gram89_run8_eq : (box5620_14_gram89_run0.bind (run row5620Orientation.signs 5 0x21303210329665929261)) = box5620_14_gram89_run8 := by decide +kernel

private theorem box5620_14_gram89_run : box5620_14_gram81_right.bind (run row5620Orientation.signs 13 0x2130321032966592926121303210329692612130321021303296) = box5620_14_gram89_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x2130321032966592926121303210329692612130321021303296 box5620_14_gram89_run0_eq (box5620_14_gram89_run8_eq)

private def box5620_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram89_run8 0 0 7 9 (-130338333218346) false).map Grid.toRows)
private def box5620_14_gram89_left : Option (Grid 12) := box5620_14_gram89_leftRows.map Grid.ofRows
private theorem box5620_14_gram89_left_eq : splitChild? row5620Orientation.signs box5620_14_gram89_run8 0 0 7 9 (-130338333218346) false = box5620_14_gram89_left := by decide +kernel

private def box5620_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram89_run8 0 0 7 9 (-130338333218346) true).map Grid.toRows)
private def box5620_14_gram89_right : Option (Grid 12) := box5620_14_gram89_rightRows.map Grid.ofRows
private theorem box5620_14_gram89_right_eq : splitChild? row5620Orientation.signs box5620_14_gram89_run8 0 0 7 9 (-130338333218346) true = box5620_14_gram89_right := by decide +kernel

private def box5620_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram89_left.bind (run row5620Orientation.signs 6 0xa173906360327190a3979063))).map Grid.toRows)
private def box5620_14_gram90_run0 : Option (Grid 12) := box5620_14_gram90_run0Rows.map Grid.ofRows
private theorem box5620_14_gram90_run0_eq : (box5620_14_gram89_left.bind (run row5620Orientation.signs 6 0xa173906360327190a3979063)) = box5620_14_gram90_run0 := by decide +kernel

private theorem box5620_14_gram90_run : box5620_14_gram89_left.bind (run row5620Orientation.signs 6 0xa173906360327190a3979063) = box5620_14_gram90_run0 :=
  box5620_14_gram90_run0_eq

private def box5620_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram90_run0 0 0 1 9 (38839610863650) false).map Grid.toRows)
private def box5620_14_gram90_left : Option (Grid 12) := box5620_14_gram90_leftRows.map Grid.ofRows
private theorem box5620_14_gram90_left_eq : splitChild? row5620Orientation.signs box5620_14_gram90_run0 0 0 1 9 (38839610863650) false = box5620_14_gram90_left := by decide +kernel

private def box5620_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram90_run0 0 0 1 9 (38839610863650) true).map Grid.toRows)
private def box5620_14_gram90_right : Option (Grid 12) := box5620_14_gram90_rightRows.map Grid.ofRows
private theorem box5620_14_gram90_right_eq : splitChild? row5620Orientation.signs box5620_14_gram90_run0 0 0 1 9 (38839610863650) true = box5620_14_gram90_right := by decide +kernel

private def box5620_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram90_left.bind (run row5620Orientation.signs 8 0xa192a152a29151a02130921051a9a197a097a2957193a06395a25062a1326032a2913291923190317190))).map Grid.toRows)
private def box5620_14_gram91_run0 : Option (Grid 12) := box5620_14_gram91_run0Rows.map Grid.ofRows
private theorem box5620_14_gram91_run0_eq : (box5620_14_gram90_left.bind (run row5620Orientation.signs 8 0xa192a152a29151a02130921051a9a197a097a2957193a06395a25062a1326032a2913291923190317190)) = box5620_14_gram91_run0 := by decide +kernel

private def box5620_14_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram91_run0.bind (run row5620Orientation.signs 8 0xa192a152a29151a02130921051a9a197a097a2957193a06395a2))).map Grid.toRows)
private def box5620_14_gram91_run8 : Option (Grid 12) := box5620_14_gram91_run8Rows.map Grid.ofRows
private theorem box5620_14_gram91_run8_eq : (box5620_14_gram91_run0.bind (run row5620Orientation.signs 8 0xa192a152a29151a02130921051a9a197a097a2957193a06395a2)) = box5620_14_gram91_run8 := by decide +kernel

private def box5620_14_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram91_run8.bind (run row5620Orientation.signs 5 0xa192a152a29151a02130))).map Grid.toRows)
private def box5620_14_gram91_run16 : Option (Grid 12) := box5620_14_gram91_run16Rows.map Grid.ofRows
private theorem box5620_14_gram91_run16_eq : (box5620_14_gram91_run8.bind (run row5620Orientation.signs 5 0xa192a152a29151a02130)) = box5620_14_gram91_run16 := by decide +kernel

private theorem box5620_14_gram91_run : box5620_14_gram90_left.bind (run row5620Orientation.signs 21 0xa192a152a29151a02130921051a9a197a097a2957193a06395a25062a1326032a2913291923190317190) = box5620_14_gram91_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0xa192a152a29151a02130921051a9a197a097a2957193a06395a25062a1326032a2913291923190317190 box5620_14_gram91_run0_eq (run_from_eq row5620Orientation.signs 8 5 0xa192a152a29151a02130921051a9a197a097a2957193a06395a2 box5620_14_gram91_run8_eq (box5620_14_gram91_run16_eq))

def box5620_14_gram91 : Tree 12 := .close 21 0xa192a152a29151a02130921051a9a197a097a2957193a06395a25062a1326032a2913291923190317190
private theorem box5620_14_gram91_checked : box5620_14_gram91.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram91_run (by decide +kernel)

private def box5620_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram90_right.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a1326032a29192617190213032103296a295906395a2a1326032a2919261213032103296a295a17395a2a132a29192617190))).map Grid.toRows)
private def box5620_14_gram92_run0 : Option (Grid 12) := box5620_14_gram92_run0Rows.map Grid.ofRows
private theorem box5620_14_gram92_run0_eq : (box5620_14_gram90_right.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a1326032a29192617190213032103296a295906395a2a1326032a2919261213032103296a295a17395a2a132a29192617190)) = box5620_14_gram92_run0 := by decide +kernel

private def box5620_14_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run0.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a1326032a29192617190213032103296a295906395a2a1326032a291926121303210))).map Grid.toRows)
private def box5620_14_gram92_run8 : Option (Grid 12) := box5620_14_gram92_run8Rows.map Grid.ofRows
private theorem box5620_14_gram92_run8_eq : (box5620_14_gram92_run0.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a1326032a29192617190213032103296a295906395a2a1326032a291926121303210)) = box5620_14_gram92_run8 := by decide +kernel

private def box5620_14_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run8.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a1326032a29192617190213032103296a295))).map Grid.toRows)
private def box5620_14_gram92_run16 : Option (Grid 12) := box5620_14_gram92_run16Rows.map Grid.ofRows
private theorem box5620_14_gram92_run16_eq : (box5620_14_gram92_run8.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a1326032a29192617190213032103296a295)) = box5620_14_gram92_run16 := by decide +kernel

private def box5620_14_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run16.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a132))).map Grid.toRows)
private def box5620_14_gram92_run24 : Option (Grid 12) := box5620_14_gram92_run24Rows.map Grid.ofRows
private theorem box5620_14_gram92_run24_eq : (box5620_14_gram92_run16.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a132)) = box5620_14_gram92_run24 := by decide +kernel

private def box5620_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run24.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190))).map Grid.toRows)
private def box5620_14_gram92_run32 : Option (Grid 12) := box5620_14_gram92_run32Rows.map Grid.ofRows
private theorem box5620_14_gram92_run32_eq : (box5620_14_gram92_run24.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190)) = box5620_14_gram92_run32 := by decide +kernel

private def box5620_14_gram92_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run32.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296))).map Grid.toRows)
private def box5620_14_gram92_run40 : Option (Grid 12) := box5620_14_gram92_run40Rows.map Grid.ofRows
private theorem box5620_14_gram92_run40_eq : (box5620_14_gram92_run32.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296)) = box5620_14_gram92_run40 := by decide +kernel

private def box5620_14_gram92_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run40.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a26592))).map Grid.toRows)
private def box5620_14_gram92_run48 : Option (Grid 12) := box5620_14_gram92_run48Rows.map Grid.ofRows
private theorem box5620_14_gram92_run48_eq : (box5620_14_gram92_run40.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a26592)) = box5620_14_gram92_run48 := by decide +kernel

private def box5620_14_gram92_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run48.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a291926195212130))).map Grid.toRows)
private def box5620_14_gram92_run56 : Option (Grid 12) := box5620_14_gram92_run56Rows.map Grid.ofRows
private theorem box5620_14_gram92_run56_eq : (box5620_14_gram92_run48.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a291926195212130)) = box5620_14_gram92_run56 := by decide +kernel

private def box5620_14_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run56.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295))).map Grid.toRows)
private def box5620_14_gram92_run64 : Option (Grid 12) := box5620_14_gram92_run64Rows.map Grid.ofRows
private theorem box5620_14_gram92_run64_eq : (box5620_14_gram92_run56.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295)) = box5620_14_gram92_run64 := by decide +kernel

private def box5620_14_gram92_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run64.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a2919261))).map Grid.toRows)
private def box5620_14_gram92_run72 : Option (Grid 12) := box5620_14_gram92_run72Rows.map Grid.ofRows
private theorem box5620_14_gram92_run72_eq : (box5620_14_gram92_run64.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a2919261)) = box5620_14_gram92_run72 := by decide +kernel

private def box5620_14_gram92_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run72.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173))).map Grid.toRows)
private def box5620_14_gram92_run80 : Option (Grid 12) := box5620_14_gram92_run80Rows.map Grid.ofRows
private theorem box5620_14_gram92_run80_eq : (box5620_14_gram92_run72.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173)) = box5620_14_gram92_run80 := by decide +kernel

private def box5620_14_gram92_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run80.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521))).map Grid.toRows)
private def box5620_14_gram92_run88 : Option (Grid 12) := box5620_14_gram92_run88Rows.map Grid.ofRows
private theorem box5620_14_gram92_run88_eq : (box5620_14_gram92_run80.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521)) = box5620_14_gram92_run88 := by decide +kernel

private def box5620_14_gram92_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run88.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a1739063))).map Grid.toRows)
private def box5620_14_gram92_run96 : Option (Grid 12) := box5620_14_gram92_run96Rows.map Grid.ofRows
private theorem box5620_14_gram92_run96_eq : (box5620_14_gram92_run88.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a1739063)) = box5620_14_gram92_run96 := by decide +kernel

private def box5620_14_gram92_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run96.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a291926195217190))).map Grid.toRows)
private def box5620_14_gram92_run104 : Option (Grid 12) := box5620_14_gram92_run104Rows.map Grid.ofRows
private theorem box5620_14_gram92_run104_eq : (box5620_14_gram92_run96.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a291926195217190)) = box5620_14_gram92_run104 := by decide +kernel

private def box5620_14_gram92_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run104.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a295))).map Grid.toRows)
private def box5620_14_gram92_run112 : Option (Grid 12) := box5620_14_gram92_run112Rows.map Grid.ofRows
private theorem box5620_14_gram92_run112_eq : (box5620_14_gram92_run104.bind (run row5620Orientation.signs 8 0x51a9a295a17395a265925062a132a29195215120321051a9a295)) = box5620_14_gram92_run112 := by decide +kernel

private def box5620_14_gram92_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_run112.bind (run row5620Orientation.signs 5 0x51a9a295a17395a26592))).map Grid.toRows)
private def box5620_14_gram92_run120 : Option (Grid 12) := box5620_14_gram92_run120Rows.map Grid.ofRows
private theorem box5620_14_gram92_run120_eq : (box5620_14_gram92_run112.bind (run row5620Orientation.signs 5 0x51a9a295a17395a26592)) = box5620_14_gram92_run120 := by decide +kernel

private theorem box5620_14_gram92_run : box5620_14_gram90_right.bind (run row5620Orientation.signs 125 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a1326032a29192617190213032103296a295906395a2a1326032a2919261213032103296a295a17395a2a132a29192617190) = box5620_14_gram92_run120 :=
  run_from_eq row5620Orientation.signs 8 117 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a1326032a29192617190213032103296a295906395a2a1326032a2919261213032103296a295a17395a2a132a29192617190 box5620_14_gram92_run0_eq (run_from_eq row5620Orientation.signs 8 109 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a1326032a29192617190213032103296a295906395a2a1326032a291926121303210 box5620_14_gram92_run8_eq (run_from_eq row5620Orientation.signs 8 101 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a1326032a29192617190213032103296a295 box5620_14_gram92_run16_eq (run_from_eq row5620Orientation.signs 8 93 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a132 box5620_14_gram92_run24_eq (run_from_eq row5620Orientation.signs 8 85 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190 box5620_14_gram92_run32_eq (run_from_eq row5620Orientation.signs 8 77 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296 box5620_14_gram92_run40_eq (run_from_eq row5620Orientation.signs 8 69 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a26592 box5620_14_gram92_run48_eq (run_from_eq row5620Orientation.signs 8 61 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a291926195212130 box5620_14_gram92_run56_eq (run_from_eq row5620Orientation.signs 8 53 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295 box5620_14_gram92_run64_eq (run_from_eq row5620Orientation.signs 8 45 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a2919261 box5620_14_gram92_run72_eq (run_from_eq row5620Orientation.signs 8 37 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173 box5620_14_gram92_run80_eq (run_from_eq row5620Orientation.signs 8 29 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521 box5620_14_gram92_run88_eq (run_from_eq row5620Orientation.signs 8 21 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a1739063 box5620_14_gram92_run96_eq (run_from_eq row5620Orientation.signs 8 13 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a291926195217190 box5620_14_gram92_run104_eq (run_from_eq row5620Orientation.signs 8 5 0x51a9a295a17395a265925062a132a29195215120321051a9a295 box5620_14_gram92_run112_eq (box5620_14_gram92_run120_eq)))))))))))))))

private def box5620_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram92_run120 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5620_14_gram92_left : Option (Grid 12) := box5620_14_gram92_leftRows.map Grid.ofRows
private theorem box5620_14_gram92_left_eq : splitChild? row5620Orientation.signs box5620_14_gram92_run120 0 0 3 9 (-140041263931378) false = box5620_14_gram92_left := by decide +kernel

private def box5620_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram92_run120 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5620_14_gram92_right : Option (Grid 12) := box5620_14_gram92_rightRows.map Grid.ofRows
private theorem box5620_14_gram92_right_eq : splitChild? row5620Orientation.signs box5620_14_gram92_run120 0 0 3 9 (-140041263931378) true = box5620_14_gram92_right := by decide +kernel

private def box5620_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_left.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a06395a25062a132a29195217590512051a9a697a397a176a295a69376937293906395a265925062a132a291903195215120))).map Grid.toRows)
private def box5620_14_gram93_run0 : Option (Grid 12) := box5620_14_gram93_run0Rows.map Grid.ofRows
private theorem box5620_14_gram93_run0_eq : (box5620_14_gram92_left.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a06395a25062a132a29195217590512051a9a697a397a176a295a69376937293906395a265925062a132a291903195215120)) = box5620_14_gram93_run0 := by decide +kernel

private def box5620_14_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram93_run0.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a06395a25062a132a29195217590512051a9a697a397a176a295a693769372939063))).map Grid.toRows)
private def box5620_14_gram93_run8 : Option (Grid 12) := box5620_14_gram93_run8Rows.map Grid.ofRows
private theorem box5620_14_gram93_run8_eq : (box5620_14_gram93_run0.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a06395a25062a132a29195217590512051a9a697a397a176a295a693769372939063)) = box5620_14_gram93_run8 := by decide +kernel

private def box5620_14_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram93_run8.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a06395a25062a132a29195217590512051a9))).map Grid.toRows)
private def box5620_14_gram93_run16 : Option (Grid 12) := box5620_14_gram93_run16Rows.map Grid.ofRows
private theorem box5620_14_gram93_run16_eq : (box5620_14_gram93_run8.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a06395a25062a132a29195217590512051a9)) = box5620_14_gram93_run16 := by decide +kernel

private def box5620_14_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram93_run16.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a063))).map Grid.toRows)
private def box5620_14_gram93_run24 : Option (Grid 12) := box5620_14_gram93_run24Rows.map Grid.ofRows
private theorem box5620_14_gram93_run24_eq : (box5620_14_gram93_run16.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a063)) = box5620_14_gram93_run24 := by decide +kernel

private def box5620_14_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram93_run24.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a9))).map Grid.toRows)
private def box5620_14_gram93_run32 : Option (Grid 12) := box5620_14_gram93_run32Rows.map Grid.ofRows
private theorem box5620_14_gram93_run32_eq : (box5620_14_gram93_run24.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a9)) = box5620_14_gram93_run32 := by decide +kernel

private def box5620_14_gram93_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram93_run32.bind (run row5620Orientation.signs 7 0x32a992a7a29792a572a5a2957293))).map Grid.toRows)
private def box5620_14_gram93_run40 : Option (Grid 12) := box5620_14_gram93_run40Rows.map Grid.ofRows
private theorem box5620_14_gram93_run40_eq : (box5620_14_gram93_run32.bind (run row5620Orientation.signs 7 0x32a992a7a29792a572a5a2957293)) = box5620_14_gram93_run40 := by decide +kernel

private theorem box5620_14_gram93_run : box5620_14_gram92_left.bind (run row5620Orientation.signs 47 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a06395a25062a132a29195217590512051a9a697a397a176a295a69376937293906395a265925062a132a291903195215120) = box5620_14_gram93_run40 :=
  run_from_eq row5620Orientation.signs 8 39 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a06395a25062a132a29195217590512051a9a697a397a176a295a69376937293906395a265925062a132a291903195215120 box5620_14_gram93_run0_eq (run_from_eq row5620Orientation.signs 8 31 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a06395a25062a132a29195217590512051a9a697a397a176a295a693769372939063 box5620_14_gram93_run8_eq (run_from_eq row5620Orientation.signs 8 23 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a06395a25062a132a29195217590512051a9 box5620_14_gram93_run16_eq (run_from_eq row5620Orientation.signs 8 15 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a063 box5620_14_gram93_run24_eq (run_from_eq row5620Orientation.signs 8 7 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a9 box5620_14_gram93_run32_eq (box5620_14_gram93_run40_eq)))))

def box5620_14_gram93 : Tree 12 := .close 47 0x32a992a7a29792a572a5a295729395a2a2919261952151a07590213051a93297a17672a5a295a693a2937163a06395a25062a132a29195217590512051a9a697a397a176a295a69376937293906395a265925062a132a291903195215120
private theorem box5620_14_gram93_checked : box5620_14_gram93.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram92_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram93_run (by decide +kernel)

private def box5620_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram92_right.bind (run row5620Orientation.signs 8 0xa291a25151902130512092103210a176a693769371936193219395a25092a291329192319031))).map Grid.toRows)
private def box5620_14_gram94_run0 : Option (Grid 12) := box5620_14_gram94_run0Rows.map Grid.ofRows
private theorem box5620_14_gram94_run0_eq : (box5620_14_gram92_right.bind (run row5620Orientation.signs 8 0xa291a25151902130512092103210a176a693769371936193219395a25092a291329192319031)) = box5620_14_gram94_run0 := by decide +kernel

private def box5620_14_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram94_run0.bind (run row5620Orientation.signs 8 0xa291a25151902130512092103210a176a69376937193))).map Grid.toRows)
private def box5620_14_gram94_run8 : Option (Grid 12) := box5620_14_gram94_run8Rows.map Grid.ofRows
private theorem box5620_14_gram94_run8_eq : (box5620_14_gram94_run0.bind (run row5620Orientation.signs 8 0xa291a25151902130512092103210a176a69376937193)) = box5620_14_gram94_run8 := by decide +kernel

private def box5620_14_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram94_run8.bind (run row5620Orientation.signs 3 0xa291a2515190))).map Grid.toRows)
private def box5620_14_gram94_run16 : Option (Grid 12) := box5620_14_gram94_run16Rows.map Grid.ofRows
private theorem box5620_14_gram94_run16_eq : (box5620_14_gram94_run8.bind (run row5620Orientation.signs 3 0xa291a2515190)) = box5620_14_gram94_run16 := by decide +kernel

private theorem box5620_14_gram94_run : box5620_14_gram92_right.bind (run row5620Orientation.signs 19 0xa291a25151902130512092103210a176a693769371936193219395a25092a291329192319031) = box5620_14_gram94_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0xa291a25151902130512092103210a176a693769371936193219395a25092a291329192319031 box5620_14_gram94_run0_eq (run_from_eq row5620Orientation.signs 8 3 0xa291a25151902130512092103210a176a69376937193 box5620_14_gram94_run8_eq (box5620_14_gram94_run16_eq))

def box5620_14_gram94 : Tree 12 := .close 19 0xa291a25151902130512092103210a176a693769371936193219395a25092a291329192319031
private theorem box5620_14_gram94_checked : box5620_14_gram94.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram92_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram94_run (by decide +kernel)

def box5620_14_gram92 : Tree 12 := .split 125 0x51a9a295a17395a265925062a132a29195215120321051a9a29595a265925062a132a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a295a173906395a265925062a1326032a29192619521719021305120321051a93296a29595a265925062a132a2919261952121305120321051a93296a295906395a265925062a1326032a2919261213032103296a295a17395a26592a132a29192617190213032103296a295a173906395a2a1326032a29192617190213032103296a295906395a2a1326032a2919261213032103296a295a17395a2a132a29192617190 3 9 (-140041263931378) box5620_14_gram93 box5620_14_gram94
private theorem box5620_14_gram92_checked : box5620_14_gram92.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram90_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram92_run box5620_14_gram92_left_eq box5620_14_gram92_right_eq box5620_14_gram93_checked box5620_14_gram94_checked

def box5620_14_gram90 : Tree 12 := .split 6 0xa173906360327190a3979063 1 9 (38839610863650) box5620_14_gram91 box5620_14_gram92
private theorem box5620_14_gram90_checked : box5620_14_gram90.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram90_run box5620_14_gram90_left_eq box5620_14_gram90_right_eq box5620_14_gram91_checked box5620_14_gram92_checked

private def box5620_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram89_right.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a132a295906395a26032a2913210a173a06321303210a697a39732967196769350626032926121303210))).map Grid.toRows)
private def box5620_14_gram95_run0 : Option (Grid 12) := box5620_14_gram95_run0Rows.map Grid.ofRows
private theorem box5620_14_gram95_run0_eq : (box5620_14_gram89_right.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a132a295906395a26032a2913210a173a06321303210a697a39732967196769350626032926121303210)) = box5620_14_gram95_run0 := by decide +kernel

private def box5620_14_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram95_run0.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a132a295906395a26032a2913210a173a06321303210a697a397))).map Grid.toRows)
private def box5620_14_gram95_run8 : Option (Grid 12) := box5620_14_gram95_run8Rows.map Grid.ofRows
private theorem box5620_14_gram95_run8_eq : (box5620_14_gram95_run0.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a132a295906395a26032a2913210a173a06321303210a697a397)) = box5620_14_gram95_run8 := by decide +kernel

private def box5620_14_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram95_run8.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a132a295906395a26032))).map Grid.toRows)
private def box5620_14_gram95_run16 : Option (Grid 12) := box5620_14_gram95_run16Rows.map Grid.ofRows
private theorem box5620_14_gram95_run16_eq : (box5620_14_gram95_run8.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a132a295906395a26032)) = box5620_14_gram95_run16 := by decide +kernel

private def box5620_14_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram95_run16.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132))).map Grid.toRows)
private def box5620_14_gram95_run24 : Option (Grid 12) := box5620_14_gram95_run24Rows.map Grid.ofRows
private theorem box5620_14_gram95_run24_eq : (box5620_14_gram95_run16.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a132a291a29595a2a132)) = box5620_14_gram95_run24 := by decide +kernel

private def box5620_14_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram95_run24.bind (run row5620Orientation.signs 3 0xa29595a2a132))).map Grid.toRows)
private def box5620_14_gram95_run32 : Option (Grid 12) := box5620_14_gram95_run32Rows.map Grid.ofRows
private theorem box5620_14_gram95_run32_eq : (box5620_14_gram95_run24.bind (run row5620Orientation.signs 3 0xa29595a2a132)) = box5620_14_gram95_run32 := by decide +kernel

private theorem box5620_14_gram95_run : box5620_14_gram89_right.bind (run row5620Orientation.signs 35 0xa29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a132a295906395a26032a2913210a173a06321303210a697a39732967196769350626032926121303210) = box5620_14_gram95_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0xa29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a132a295906395a26032a2913210a173a06321303210a697a39732967196769350626032926121303210 box5620_14_gram95_run0_eq (run_from_eq row5620Orientation.signs 8 19 0xa29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a132a295906395a26032a2913210a173a06321303210a697a397 box5620_14_gram95_run8_eq (run_from_eq row5620Orientation.signs 8 11 0xa29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a132a295906395a26032 box5620_14_gram95_run16_eq (run_from_eq row5620Orientation.signs 8 3 0xa29595a2a132a291a29595a2a132a291a29595a2a132 box5620_14_gram95_run24_eq (box5620_14_gram95_run32_eq))))

private def box5620_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram95_run32 0 0 1 9 (38839610863650) false).map Grid.toRows)
private def box5620_14_gram95_left : Option (Grid 12) := box5620_14_gram95_leftRows.map Grid.ofRows
private theorem box5620_14_gram95_left_eq : splitChild? row5620Orientation.signs box5620_14_gram95_run32 0 0 1 9 (38839610863650) false = box5620_14_gram95_left := by decide +kernel

private def box5620_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram95_run32 0 0 1 9 (38839610863650) true).map Grid.toRows)
private def box5620_14_gram95_right : Option (Grid 12) := box5620_14_gram95_rightRows.map Grid.ofRows
private theorem box5620_14_gram95_right_eq : splitChild? row5620Orientation.signs box5620_14_gram95_run32 0 0 1 9 (38839610863650) true = box5620_14_gram95_right := by decide +kernel

private def box5620_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram95_left.bind (run row5620Orientation.signs 8 0xa192a152a29151a02130921051a9a176a295719395a2a132a2913291923190317190))).map Grid.toRows)
private def box5620_14_gram96_run0 : Option (Grid 12) := box5620_14_gram96_run0Rows.map Grid.ofRows
private theorem box5620_14_gram96_run0_eq : (box5620_14_gram95_left.bind (run row5620Orientation.signs 8 0xa192a152a29151a02130921051a9a176a295719395a2a132a2913291923190317190)) = box5620_14_gram96_run0 := by decide +kernel

private def box5620_14_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram96_run0.bind (run row5620Orientation.signs 8 0xa192a152a29151a02130921051a9a176a295))).map Grid.toRows)
private def box5620_14_gram96_run8 : Option (Grid 12) := box5620_14_gram96_run8Rows.map Grid.ofRows
private theorem box5620_14_gram96_run8_eq : (box5620_14_gram96_run0.bind (run row5620Orientation.signs 8 0xa192a152a29151a02130921051a9a176a295)) = box5620_14_gram96_run8 := by decide +kernel

private def box5620_14_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram96_run8.bind (run row5620Orientation.signs 1 0xa192))).map Grid.toRows)
private def box5620_14_gram96_run16 : Option (Grid 12) := box5620_14_gram96_run16Rows.map Grid.ofRows
private theorem box5620_14_gram96_run16_eq : (box5620_14_gram96_run8.bind (run row5620Orientation.signs 1 0xa192)) = box5620_14_gram96_run16 := by decide +kernel

private theorem box5620_14_gram96_run : box5620_14_gram95_left.bind (run row5620Orientation.signs 17 0xa192a152a29151a02130921051a9a176a295719395a2a132a2913291923190317190) = box5620_14_gram96_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0xa192a152a29151a02130921051a9a176a295719395a2a132a2913291923190317190 box5620_14_gram96_run0_eq (run_from_eq row5620Orientation.signs 8 1 0xa192a152a29151a02130921051a9a176a295 box5620_14_gram96_run8_eq (box5620_14_gram96_run16_eq))

def box5620_14_gram96 : Tree 12 := .close 17 0xa192a152a29151a02130921051a9a176a295719395a2a132a2913291923190317190
private theorem box5620_14_gram96_checked : box5620_14_gram96.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram96_run (by decide +kernel)

private def box5620_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram95_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a2919261759021303210329672a5a295906395a265925062a1326032a2919261759021303296a29595a26592a132a2919261))).map Grid.toRows)
private def box5620_14_gram97_run0 : Option (Grid 12) := box5620_14_gram97_run0Rows.map Grid.ofRows
private theorem box5620_14_gram97_run0_eq : (box5620_14_gram95_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a2919261759021303210329672a5a295906395a265925062a1326032a2919261759021303296a29595a26592a132a2919261)) = box5620_14_gram97_run0 := by decide +kernel

private def box5620_14_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram97_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a2919261759021303210329672a5a295906395a265925062a1326032a29192617590))).map Grid.toRows)
private def box5620_14_gram97_run8 : Option (Grid 12) := box5620_14_gram97_run8Rows.map Grid.ofRows
private theorem box5620_14_gram97_run8_eq : (box5620_14_gram97_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a2919261759021303210329672a5a295906395a265925062a1326032a29192617590)) = box5620_14_gram97_run8 := by decide +kernel

private def box5620_14_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram97_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a2919261759021303210329672a5a2959063))).map Grid.toRows)
private def box5620_14_gram97_run16 : Option (Grid 12) := box5620_14_gram97_run16Rows.map Grid.ofRows
private theorem box5620_14_gram97_run16_eq : (box5620_14_gram97_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a2919261759021303210329672a5a2959063)) = box5620_14_gram97_run16 := by decide +kernel

private def box5620_14_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram97_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a291))).map Grid.toRows)
private def box5620_14_gram97_run24 : Option (Grid 12) := box5620_14_gram97_run24Rows.map Grid.ofRows
private theorem box5620_14_gram97_run24_eq : (box5620_14_gram97_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a291)) = box5620_14_gram97_run24 := by decide +kernel

private def box5620_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram97_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293))).map Grid.toRows)
private def box5620_14_gram97_run32 : Option (Grid 12) := box5620_14_gram97_run32Rows.map Grid.ofRows
private theorem box5620_14_gram97_run32_eq : (box5620_14_gram97_run24.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293)) = box5620_14_gram97_run32 := by decide +kernel

private def box5620_14_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram97_run32.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a291))).map Grid.toRows)
private def box5620_14_gram97_run40 : Option (Grid 12) := box5620_14_gram97_run40Rows.map Grid.ofRows
private theorem box5620_14_gram97_run40_eq : (box5620_14_gram97_run32.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a291)) = box5620_14_gram97_run40 := by decide +kernel

private def box5620_14_gram97_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram97_run40.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293))).map Grid.toRows)
private def box5620_14_gram97_run48 : Option (Grid 12) := box5620_14_gram97_run48Rows.map Grid.ofRows
private theorem box5620_14_gram97_run48_eq : (box5620_14_gram97_run40.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293)) = box5620_14_gram97_run48 := by decide +kernel

private def box5620_14_gram97_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram97_run48.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a291))).map Grid.toRows)
private def box5620_14_gram97_run56 : Option (Grid 12) := box5620_14_gram97_run56Rows.map Grid.ofRows
private theorem box5620_14_gram97_run56_eq : (box5620_14_gram97_run48.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a291)) = box5620_14_gram97_run56 := by decide +kernel

private def box5620_14_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram97_run56.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295))).map Grid.toRows)
private def box5620_14_gram97_run64 : Option (Grid 12) := box5620_14_gram97_run64Rows.map Grid.ofRows
private theorem box5620_14_gram97_run64_eq : (box5620_14_gram97_run56.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295)) = box5620_14_gram97_run64 := by decide +kernel

private def box5620_14_gram97_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram97_run64.bind (run row5620Orientation.signs 7 0x72a5a295729395a2a29192619521))).map Grid.toRows)
private def box5620_14_gram97_run72 : Option (Grid 12) := box5620_14_gram97_run72Rows.map Grid.ofRows
private theorem box5620_14_gram97_run72_eq : (box5620_14_gram97_run64.bind (run row5620Orientation.signs 7 0x72a5a295729395a2a29192619521)) = box5620_14_gram97_run72 := by decide +kernel

private theorem box5620_14_gram97_run : box5620_14_gram95_right.bind (run row5620Orientation.signs 79 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a2919261759021303210329672a5a295906395a265925062a1326032a2919261759021303296a29595a26592a132a2919261) = box5620_14_gram97_run72 :=
  run_from_eq row5620Orientation.signs 8 71 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a2919261759021303210329672a5a295906395a265925062a1326032a2919261759021303296a29595a26592a132a2919261 box5620_14_gram97_run0_eq (run_from_eq row5620Orientation.signs 8 63 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a2919261759021303210329672a5a295906395a265925062a1326032a29192617590 box5620_14_gram97_run8_eq (run_from_eq row5620Orientation.signs 8 55 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a2919261759021303210329672a5a2959063 box5620_14_gram97_run16_eq (run_from_eq row5620Orientation.signs 8 47 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a291 box5620_14_gram97_run24_eq (run_from_eq row5620Orientation.signs 8 39 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293 box5620_14_gram97_run32_eq (run_from_eq row5620Orientation.signs 8 31 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a291 box5620_14_gram97_run40_eq (run_from_eq row5620Orientation.signs 8 23 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293 box5620_14_gram97_run48_eq (run_from_eq row5620Orientation.signs 8 15 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a291 box5620_14_gram97_run56_eq (run_from_eq row5620Orientation.signs 8 7 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295 box5620_14_gram97_run64_eq (box5620_14_gram97_run72_eq)))))))))

def box5620_14_gram97 : Tree 12 := .close 79 0x72a5a295729395a2a29192619521759021305120321051a9329772a5a295a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a250a27192a1326032a2919261759021303210329772a5a2957293a173906395a271925062a1326032a2919261759021303210329672a5a295906395a265925062a1326032a2919261759021303296a29595a26592a132a2919261
private theorem box5620_14_gram97_checked : box5620_14_gram97.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram97_run (by decide +kernel)

def box5620_14_gram95 : Tree 12 := .split 35 0xa29595a2a132a291a29595a2a132a291a29595a2a132a29595a2a291a132a295906395a26032a2913210a173a06321303210a697a39732967196769350626032926121303210 1 9 (38839610863650) box5620_14_gram96 box5620_14_gram97
private theorem box5620_14_gram95_checked : box5620_14_gram95.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram89_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram95_run box5620_14_gram95_left_eq box5620_14_gram95_right_eq box5620_14_gram96_checked box5620_14_gram97_checked

def box5620_14_gram89 : Tree 12 := .split 13 0x2130321032966592926121303210329692612130321021303296 7 9 (-130338333218346) box5620_14_gram90 box5620_14_gram95
private theorem box5620_14_gram89_checked : box5620_14_gram89.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram81_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram89_run box5620_14_gram89_left_eq box5620_14_gram89_right_eq box5620_14_gram90_checked box5620_14_gram95_checked

def box5620_14_gram81 : Tree 12 := .split 0 0x0 3 9 (-149939572190111) box5620_14_gram82 box5620_14_gram89
theorem box5620_14_gram81_checked : box5620_14_gram81.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram80_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram81_run box5620_14_gram81_left_eq box5620_14_gram81_right_eq box5620_14_gram82_checked box5620_14_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
