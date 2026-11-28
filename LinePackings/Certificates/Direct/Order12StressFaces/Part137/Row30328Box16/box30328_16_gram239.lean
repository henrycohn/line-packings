module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box16.Bounds

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_16_gram239_run : box30328_16_gram238_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram238_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram238_left

private def box30328_16_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram238_left 0 0 0 5 (183840956603773) false).map Grid.toRows)
private def box30328_16_gram239_left : Option (Grid 12) := box30328_16_gram239_leftRows.map Grid.ofRows
private theorem box30328_16_gram239_left_eq : splitChild? row30328Orientation.signs box30328_16_gram238_left 0 0 0 5 (183840956603773) false = box30328_16_gram239_left := by decide +kernel

private def box30328_16_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram238_left 0 0 0 5 (183840956603773) true).map Grid.toRows)
private def box30328_16_gram239_right : Option (Grid 12) := box30328_16_gram239_rightRows.map Grid.ofRows
private theorem box30328_16_gram239_right_eq : splitChild? row30328Orientation.signs box30328_16_gram238_left 0 0 0 5 (183840956603773) true = box30328_16_gram239_right := by decide +kernel

private def box30328_16_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram239_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_16_gram240_run0 : Option (Grid 12) := box30328_16_gram240_run0Rows.map Grid.ofRows
private theorem box30328_16_gram240_run0_eq : (box30328_16_gram239_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_16_gram240_run0 := by decide +kernel

private theorem box30328_16_gram240_run : box30328_16_gram239_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_16_gram240_run0 :=
  box30328_16_gram240_run0_eq

private def box30328_16_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram240_run0 0 0 0 7 (91492429629098) false).map Grid.toRows)
private def box30328_16_gram240_left : Option (Grid 12) := box30328_16_gram240_leftRows.map Grid.ofRows
private theorem box30328_16_gram240_left_eq : splitChild? row30328Orientation.signs box30328_16_gram240_run0 0 0 0 7 (91492429629098) false = box30328_16_gram240_left := by decide +kernel

private def box30328_16_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram240_run0 0 0 0 7 (91492429629098) true).map Grid.toRows)
private def box30328_16_gram240_right : Option (Grid 12) := box30328_16_gram240_rightRows.map Grid.ofRows
private theorem box30328_16_gram240_right_eq : splitChild? row30328Orientation.signs box30328_16_gram240_run0 0 0 0 7 (91492429629098) true = box30328_16_gram240_right := by decide +kernel

private theorem box30328_16_gram241_run : box30328_16_gram240_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram240_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram240_left

private def box30328_16_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram240_left 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram241_left : Option (Grid 12) := box30328_16_gram241_leftRows.map Grid.ofRows
private theorem box30328_16_gram241_left_eq : splitChild? row30328Orientation.signs box30328_16_gram240_left 0 0 5 7 (-185323202973695) false = box30328_16_gram241_left := by decide +kernel

private def box30328_16_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram240_left 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram241_right : Option (Grid 12) := box30328_16_gram241_rightRows.map Grid.ofRows
private theorem box30328_16_gram241_right_eq : splitChild? row30328Orientation.signs box30328_16_gram240_left 0 0 5 7 (-185323202973695) true = box30328_16_gram241_right := by decide +kernel

private def box30328_16_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram241_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram242_run0 : Option (Grid 12) := box30328_16_gram242_run0Rows.map Grid.ofRows
private theorem box30328_16_gram242_run0_eq : (box30328_16_gram241_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram242_run0 := by decide +kernel

private theorem box30328_16_gram242_run : box30328_16_gram241_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram242_run0 :=
  box30328_16_gram242_run0_eq

def box30328_16_gram242 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram242_checked : box30328_16_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram241_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram242_run (by decide +kernel)

private def box30328_16_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram241_right.bind (run row30328Orientation.signs 32 0xa072b052a051a1b0b2a072a0a072b071a051a1b071b072b5a0b571a5b0a56372b052a1b0b2a072a0327072b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_16_gram243_run0 : Option (Grid 12) := box30328_16_gram243_run0Rows.map Grid.ofRows
private theorem box30328_16_gram243_run0_eq : (box30328_16_gram241_right.bind (run row30328Orientation.signs 32 0xa072b052a051a1b0b2a072a0a072b071a051a1b071b072b5a0b571a5b0a56372b052a1b0b2a072a0327072b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_16_gram243_run0 := by decide +kernel

private def box30328_16_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram243_run0.bind (run row30328Orientation.signs 8 0xa072b052a051a1b0b2a072a0a072b071))).map Grid.toRows)
private def box30328_16_gram243_run32 : Option (Grid 12) := box30328_16_gram243_run32Rows.map Grid.ofRows
private theorem box30328_16_gram243_run32_eq : (box30328_16_gram243_run0.bind (run row30328Orientation.signs 8 0xa072b052a051a1b0b2a072a0a072b071)) = box30328_16_gram243_run32 := by decide +kernel

private theorem box30328_16_gram243_run : box30328_16_gram241_right.bind (run row30328Orientation.signs 40 0xa072b052a051a1b0b2a072a0a072b071a051a1b071b072b5a0b571a5b0a56372b052a1b0b2a072a0327072b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_16_gram243_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xa072b052a051a1b0b2a072a0a072b071a051a1b071b072b5a0b571a5b0a56372b052a1b0b2a072a0327072b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_16_gram243_run0_eq (box30328_16_gram243_run32_eq)

private def box30328_16_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram243_run32 0 0 0 5 (172297390731938) false).map Grid.toRows)
private def box30328_16_gram243_left : Option (Grid 12) := box30328_16_gram243_leftRows.map Grid.ofRows
private theorem box30328_16_gram243_left_eq : splitChild? row30328Orientation.signs box30328_16_gram243_run32 0 0 0 5 (172297390731938) false = box30328_16_gram243_left := by decide +kernel

private def box30328_16_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram243_run32 0 0 0 5 (172297390731938) true).map Grid.toRows)
private def box30328_16_gram243_right : Option (Grid 12) := box30328_16_gram243_rightRows.map Grid.ofRows
private theorem box30328_16_gram243_right_eq : splitChild? row30328Orientation.signs box30328_16_gram243_run32 0 0 0 5 (172297390731938) true = box30328_16_gram243_right := by decide +kernel

private def box30328_16_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram243_left.bind (run row30328Orientation.signs 32 0x8320827632767685638572858073865382535382876280528532653272a032a08730658782b663858653a2538253538280528732653263b882b68653653232a063b853b786738253a372a07265a0b3a082a072a032a063b8a8b7867382738073a8538753a372a051ba21a6b0b3a032a06370531063b8a372a1726072b05286b1b271b3a072a032a03170a37261723172a07271b072a032a0a372a072b052b271b071a051a1b071b072a032a0a0b5b0a5a372b052a051a1b0b2a072a032702150))).map Grid.toRows)
private def box30328_16_gram244_run0 : Option (Grid 12) := box30328_16_gram244_run0Rows.map Grid.ofRows
private theorem box30328_16_gram244_run0_eq : (box30328_16_gram243_left.bind (run row30328Orientation.signs 32 0x8320827632767685638572858073865382535382876280528532653272a032a08730658782b663858653a2538253538280528732653263b882b68653653232a063b853b786738253a372a07265a0b3a082a072a032a063b8a8b7867382738073a8538753a372a051ba21a6b0b3a032a06370531063b8a372a1726072b05286b1b271b3a072a032a03170a37261723172a07271b072a032a0a372a072b052b271b071a051a1b071b072a032a0a0b5b0a5a372b052a051a1b0b2a072a032702150)) = box30328_16_gram244_run0 := by decide +kernel

private def box30328_16_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram244_run0.bind (run row30328Orientation.signs 32 0x8320827632767685638572858073865382535382876280528532653272a032a08730658782b663858653a2538253538280528732653263b882b68653653232a063b853b786738253a372a07265a0b3a082a072a032a063b8a8b7867382738073a8538753a372a051ba21a6b0b3a032a06370531063b8a372a1726072b05286b1))).map Grid.toRows)
private def box30328_16_gram244_run32 : Option (Grid 12) := box30328_16_gram244_run32Rows.map Grid.ofRows
private theorem box30328_16_gram244_run32_eq : (box30328_16_gram244_run0.bind (run row30328Orientation.signs 32 0x8320827632767685638572858073865382535382876280528532653272a032a08730658782b663858653a2538253538280528732653263b882b68653653232a063b853b786738253a372a07265a0b3a082a072a032a063b8a8b7867382738073a8538753a372a051ba21a6b0b3a032a06370531063b8a372a1726072b05286b1)) = box30328_16_gram244_run32 := by decide +kernel

private def box30328_16_gram244_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram244_run32.bind (run row30328Orientation.signs 32 0x8320827632767685638572858073865382535382876280528532653272a032a08730658782b663858653a2538253538280528732653263b882b68653653232a0))).map Grid.toRows)
private def box30328_16_gram244_run64 : Option (Grid 12) := box30328_16_gram244_run64Rows.map Grid.ofRows
private theorem box30328_16_gram244_run64_eq : (box30328_16_gram244_run32.bind (run row30328Orientation.signs 32 0x8320827632767685638572858073865382535382876280528532653272a032a08730658782b663858653a2538253538280528732653263b882b68653653232a0)) = box30328_16_gram244_run64 := by decide +kernel

private theorem box30328_16_gram244_run : box30328_16_gram243_left.bind (run row30328Orientation.signs 96 0x8320827632767685638572858073865382535382876280528532653272a032a08730658782b663858653a2538253538280528732653263b882b68653653232a063b853b786738253a372a07265a0b3a082a072a032a063b8a8b7867382738073a8538753a372a051ba21a6b0b3a032a06370531063b8a372a1726072b05286b1b271b3a072a032a03170a37261723172a07271b072a032a0a372a072b052b271b071a051a1b071b072a032a0a0b5b0a5a372b052a051a1b0b2a072a032702150) = box30328_16_gram244_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x8320827632767685638572858073865382535382876280528532653272a032a08730658782b663858653a2538253538280528732653263b882b68653653232a063b853b786738253a372a07265a0b3a082a072a032a063b8a8b7867382738073a8538753a372a051ba21a6b0b3a032a06370531063b8a372a1726072b05286b1b271b3a072a032a03170a37261723172a07271b072a032a0a372a072b052b271b071a051a1b071b072a032a0a0b5b0a5a372b052a051a1b0b2a072a032702150 box30328_16_gram244_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x8320827632767685638572858073865382535382876280528532653272a032a08730658782b663858653a2538253538280528732653263b882b68653653232a063b853b786738253a372a07265a0b3a082a072a032a063b8a8b7867382738073a8538753a372a051ba21a6b0b3a032a06370531063b8a372a1726072b05286b1 box30328_16_gram244_run32_eq (box30328_16_gram244_run64_eq))

def box30328_16_gram244 : Tree 12 := .close 96 0x8320827632767685638572858073865382535382876280528532653272a032a08730658782b663858653a2538253538280528732653263b882b68653653232a063b853b786738253a372a07265a0b3a082a072a032a063b8a8b7867382738073a8538753a372a051ba21a6b0b3a032a06370531063b8a372a1726072b05286b1b271b3a072a032a03170a37261723172a07271b072a032a0a372a072b052b271b071a051a1b071b072a032a0a0b5b0a5a372b052a051a1b0b2a072a032702150
private theorem box30328_16_gram244_checked : box30328_16_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram243_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram244_run (by decide +kernel)

private def box30328_16_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram243_right.bind (run row30328Orientation.signs 32 0xa2b5a0b58073a853a37287b0b2a032a05310b0a5a37231726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a8b7a2b5a0b5b1a5b0a5b052a051ba2187b0a1b0b2a0a3708230a0b5b0a58073b052a051ba2187b0a1b0b2a03270a0b5b0a572a053702150))).map Grid.toRows)
private def box30328_16_gram245_run0 : Option (Grid 12) := box30328_16_gram245_run0Rows.map Grid.ofRows
private theorem box30328_16_gram245_run0_eq : (box30328_16_gram243_right.bind (run row30328Orientation.signs 32 0xa2b5a0b58073a853a37287b0b2a032a05310b0a5a37231726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a8b7a2b5a0b5b1a5b0a5b052a051ba2187b0a1b0b2a0a3708230a0b5b0a58073b052a051ba2187b0a1b0b2a03270a0b5b0a572a053702150)) = box30328_16_gram245_run0 := by decide +kernel

private def box30328_16_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram245_run0.bind (run row30328Orientation.signs 32 0xa2b5a0b58073a853a37287b0b2a032a05310b0a5a37231726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21))).map Grid.toRows)
private def box30328_16_gram245_run32 : Option (Grid 12) := box30328_16_gram245_run32Rows.map Grid.ofRows
private theorem box30328_16_gram245_run32_eq : (box30328_16_gram245_run0.bind (run row30328Orientation.signs 32 0xa2b5a0b58073a853a37287b0b2a032a05310b0a5a37231726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21)) = box30328_16_gram245_run32 := by decide +kernel

private def box30328_16_gram245_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram245_run32.bind (run row30328Orientation.signs 7 0xa2b5a0b58073a853a37287b0b2a0))).map Grid.toRows)
private def box30328_16_gram245_run64 : Option (Grid 12) := box30328_16_gram245_run64Rows.map Grid.ofRows
private theorem box30328_16_gram245_run64_eq : (box30328_16_gram245_run32.bind (run row30328Orientation.signs 7 0xa2b5a0b58073a853a37287b0b2a0)) = box30328_16_gram245_run64 := by decide +kernel

private theorem box30328_16_gram245_run : box30328_16_gram243_right.bind (run row30328Orientation.signs 71 0xa2b5a0b58073a853a37287b0b2a032a05310b0a5a37231726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a8b7a2b5a0b5b1a5b0a5b052a051ba2187b0a1b0b2a0a3708230a0b5b0a58073b052a051ba2187b0a1b0b2a03270a0b5b0a572a053702150) = box30328_16_gram245_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0xa2b5a0b58073a853a37287b0b2a032a05310b0a5a37231726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a8b7a2b5a0b5b1a5b0a5b052a051ba2187b0a1b0b2a0a3708230a0b5b0a58073b052a051ba2187b0a1b0b2a03270a0b5b0a572a053702150 box30328_16_gram245_run0_eq (run_from_eq row30328Orientation.signs 32 7 0xa2b5a0b58073a853a37287b0b2a032a05310b0a5a37231726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21 box30328_16_gram245_run32_eq (box30328_16_gram245_run64_eq))

private def box30328_16_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram245_run64 0 0 0 7 (79948863757263) false).map Grid.toRows)
private def box30328_16_gram245_left : Option (Grid 12) := box30328_16_gram245_leftRows.map Grid.ofRows
private theorem box30328_16_gram245_left_eq : splitChild? row30328Orientation.signs box30328_16_gram245_run64 0 0 0 7 (79948863757263) false = box30328_16_gram245_left := by decide +kernel

private def box30328_16_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram245_run64 0 0 0 7 (79948863757263) true).map Grid.toRows)
private def box30328_16_gram245_right : Option (Grid 12) := box30328_16_gram245_rightRows.map Grid.ofRows
private theorem box30328_16_gram245_right_eq : splitChild? row30328Orientation.signs box30328_16_gram245_run64 0 0 0 7 (79948863757263) true = box30328_16_gram245_right := by decide +kernel

private def box30328_16_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram245_left.bind (run row30328Orientation.signs 32 0x86535382853265326370763063b882b68653825365726532b3105310321063b853b7b1a58673b37063703170b31063b88673875365b2b3a2a17231726072b07171b082a072a032a0a37063705370))).map Grid.toRows)
private def box30328_16_gram246_run0 : Option (Grid 12) := box30328_16_gram246_run0Rows.map Grid.ofRows
private theorem box30328_16_gram246_run0_eq : (box30328_16_gram245_left.bind (run row30328Orientation.signs 32 0x86535382853265326370763063b882b68653825365726532b3105310321063b853b7b1a58673b37063703170b31063b88673875365b2b3a2a17231726072b07171b082a072a032a0a37063705370)) = box30328_16_gram246_run0 := by decide +kernel

private def box30328_16_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram246_run0.bind (run row30328Orientation.signs 7 0x86535382853265326370763063b8))).map Grid.toRows)
private def box30328_16_gram246_run32 : Option (Grid 12) := box30328_16_gram246_run32Rows.map Grid.ofRows
private theorem box30328_16_gram246_run32_eq : (box30328_16_gram246_run0.bind (run row30328Orientation.signs 7 0x86535382853265326370763063b8)) = box30328_16_gram246_run32 := by decide +kernel

private theorem box30328_16_gram246_run : box30328_16_gram245_left.bind (run row30328Orientation.signs 39 0x86535382853265326370763063b882b68653825365726532b3105310321063b853b7b1a58673b37063703170b31063b88673875365b2b3a2a17231726072b07171b082a072a032a0a37063705370) = box30328_16_gram246_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x86535382853265326370763063b882b68653825365726532b3105310321063b853b7b1a58673b37063703170b31063b88673875365b2b3a2a17231726072b07171b082a072a032a0a37063705370 box30328_16_gram246_run0_eq (box30328_16_gram246_run32_eq)

def box30328_16_gram246 : Tree 12 := .close 39 0x86535382853265326370763063b882b68653825365726532b3105310321063b853b7b1a58673b37063703170b31063b88673875365b2b3a2a17231726072b07171b082a072a032a0a37063705370
private theorem box30328_16_gram246_checked : box30328_16_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram245_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram246_run (by decide +kernel)

private def box30328_16_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram245_right.bind (run row30328Orientation.signs 24 0x652060b880b665838073867287626370531063b882b6b3a58673875382536572607282a0637053703270317072507150))).map Grid.toRows)
private def box30328_16_gram247_run0 : Option (Grid 12) := box30328_16_gram247_run0Rows.map Grid.ofRows
private theorem box30328_16_gram247_run0_eq : (box30328_16_gram245_right.bind (run row30328Orientation.signs 24 0x652060b880b665838073867287626370531063b882b6b3a58673875382536572607282a0637053703270317072507150)) = box30328_16_gram247_run0 := by decide +kernel

private theorem box30328_16_gram247_run : box30328_16_gram245_right.bind (run row30328Orientation.signs 24 0x652060b880b665838073867287626370531063b882b6b3a58673875382536572607282a0637053703270317072507150) = box30328_16_gram247_run0 :=
  box30328_16_gram247_run0_eq

def box30328_16_gram247 : Tree 12 := .close 24 0x652060b880b665838073867287626370531063b882b6b3a58673875382536572607282a0637053703270317072507150
private theorem box30328_16_gram247_checked : box30328_16_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram245_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram247_run (by decide +kernel)

def box30328_16_gram245 : Tree 12 := .split 71 0xa2b5a0b58073a853a37287b0b2a032a05310b0a5a37231726072b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5a372b052a051ba21a1b0b2a072a032a0a2b5a0b5b1a5b0a5a372b052a051ba21a1b0b2a072a032a0a8b7a2b5a0b5b1a5b0a5b052a051ba2187b0a1b0b2a0a3708230a0b5b0a58073b052a051ba2187b0a1b0b2a03270a0b5b0a572a053702150 0 7 (79948863757263) box30328_16_gram246 box30328_16_gram247
private theorem box30328_16_gram245_checked : box30328_16_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram243_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram245_run box30328_16_gram245_left_eq box30328_16_gram245_right_eq box30328_16_gram246_checked box30328_16_gram247_checked

def box30328_16_gram243 : Tree 12 := .split 40 0xa072b052a051a1b0b2a072a0a072b071a051a1b071b072b5a0b571a5b0a56372b052a1b0b2a072a0327072b5b052a051a1b0b2a072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (172297390731938) box30328_16_gram244 box30328_16_gram245
private theorem box30328_16_gram243_checked : box30328_16_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram241_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram243_run box30328_16_gram243_left_eq box30328_16_gram243_right_eq box30328_16_gram244_checked box30328_16_gram245_checked

def box30328_16_gram241 : Tree 12 := .split 0 0x0 5 7 (-185323202973695) box30328_16_gram242 box30328_16_gram243
private theorem box30328_16_gram241_checked : box30328_16_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram240_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram241_run box30328_16_gram241_left_eq box30328_16_gram241_right_eq box30328_16_gram242_checked box30328_16_gram243_checked

private def box30328_16_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram240_right.bind (run row30328Orientation.signs 7 0xb27171a5a073a172725071507230))).map Grid.toRows)
private def box30328_16_gram248_run0 : Option (Grid 12) := box30328_16_gram248_run0Rows.map Grid.ofRows
private theorem box30328_16_gram248_run0_eq : (box30328_16_gram240_right.bind (run row30328Orientation.signs 7 0xb27171a5a073a172725071507230)) = box30328_16_gram248_run0 := by decide +kernel

private theorem box30328_16_gram248_run : box30328_16_gram240_right.bind (run row30328Orientation.signs 7 0xb27171a5a073a172725071507230) = box30328_16_gram248_run0 :=
  box30328_16_gram248_run0_eq

private def box30328_16_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram248_run0 0 0 5 7 (-185323202973695) false).map Grid.toRows)
private def box30328_16_gram248_left : Option (Grid 12) := box30328_16_gram248_leftRows.map Grid.ofRows
private theorem box30328_16_gram248_left_eq : splitChild? row30328Orientation.signs box30328_16_gram248_run0 0 0 5 7 (-185323202973695) false = box30328_16_gram248_left := by decide +kernel

private def box30328_16_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram248_run0 0 0 5 7 (-185323202973695) true).map Grid.toRows)
private def box30328_16_gram248_right : Option (Grid 12) := box30328_16_gram248_rightRows.map Grid.ofRows
private theorem box30328_16_gram248_right_eq : splitChild? row30328Orientation.signs box30328_16_gram248_run0 0 0 5 7 (-185323202973695) true = box30328_16_gram248_right := by decide +kernel

private def box30328_16_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram248_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram249_run0 : Option (Grid 12) := box30328_16_gram249_run0Rows.map Grid.ofRows
private theorem box30328_16_gram249_run0_eq : (box30328_16_gram248_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram249_run0 := by decide +kernel

private theorem box30328_16_gram249_run : box30328_16_gram248_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram249_run0 :=
  box30328_16_gram249_run0_eq

def box30328_16_gram249 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram249_checked : box30328_16_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram248_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram249_run (by decide +kernel)

private def box30328_16_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram248_right.bind (run row30328Orientation.signs 11 0x71a5a1b072b56372b052b2a03270a0b5b0a5ba75b052))).map Grid.toRows)
private def box30328_16_gram250_run0 : Option (Grid 12) := box30328_16_gram250_run0Rows.map Grid.ofRows
private theorem box30328_16_gram250_run0_eq : (box30328_16_gram248_right.bind (run row30328Orientation.signs 11 0x71a5a1b072b56372b052b2a03270a0b5b0a5ba75b052)) = box30328_16_gram250_run0 := by decide +kernel

private theorem box30328_16_gram250_run : box30328_16_gram248_right.bind (run row30328Orientation.signs 11 0x71a5a1b072b56372b052b2a03270a0b5b0a5ba75b052) = box30328_16_gram250_run0 :=
  box30328_16_gram250_run0_eq

private def box30328_16_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram250_run0 0 0 0 5 (172297390731938) false).map Grid.toRows)
private def box30328_16_gram250_left : Option (Grid 12) := box30328_16_gram250_leftRows.map Grid.ofRows
private theorem box30328_16_gram250_left_eq : splitChild? row30328Orientation.signs box30328_16_gram250_run0 0 0 0 5 (172297390731938) false = box30328_16_gram250_left := by decide +kernel

private def box30328_16_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram250_run0 0 0 0 5 (172297390731938) true).map Grid.toRows)
private def box30328_16_gram250_right : Option (Grid 12) := box30328_16_gram250_rightRows.map Grid.ofRows
private theorem box30328_16_gram250_right_eq : splitChild? row30328Orientation.signs box30328_16_gram250_run0 0 0 0 5 (172297390731938) true = box30328_16_gram250_right := by decide +kernel

private def box30328_16_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram250_left.bind (run row30328Orientation.signs 32 0x3172b3a032a0a8b7a0b5b0a58073a853a372b052a05187b0a1b0b2a032a0a0b5b0a58073a372b052a05187b0a1b0b2a08230a0b5b0a58073a0515370327072502150))).map Grid.toRows)
private def box30328_16_gram251_run0 : Option (Grid 12) := box30328_16_gram251_run0Rows.map Grid.ofRows
private theorem box30328_16_gram251_run0_eq : (box30328_16_gram250_left.bind (run row30328Orientation.signs 32 0x3172b3a032a0a8b7a0b5b0a58073a853a372b052a05187b0a1b0b2a032a0a0b5b0a58073a372b052a05187b0a1b0b2a08230a0b5b0a58073a0515370327072502150)) = box30328_16_gram251_run0 := by decide +kernel

private def box30328_16_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram251_run0.bind (run row30328Orientation.signs 1 0x3172))).map Grid.toRows)
private def box30328_16_gram251_run32 : Option (Grid 12) := box30328_16_gram251_run32Rows.map Grid.ofRows
private theorem box30328_16_gram251_run32_eq : (box30328_16_gram251_run0.bind (run row30328Orientation.signs 1 0x3172)) = box30328_16_gram251_run32 := by decide +kernel

private theorem box30328_16_gram251_run : box30328_16_gram250_left.bind (run row30328Orientation.signs 33 0x3172b3a032a0a8b7a0b5b0a58073a853a372b052a05187b0a1b0b2a032a0a0b5b0a58073a372b052a05187b0a1b0b2a08230a0b5b0a58073a0515370327072502150) = box30328_16_gram251_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x3172b3a032a0a8b7a0b5b0a58073a853a372b052a05187b0a1b0b2a032a0a0b5b0a58073a372b052a05187b0a1b0b2a08230a0b5b0a58073a0515370327072502150 box30328_16_gram251_run0_eq (box30328_16_gram251_run32_eq)

private def box30328_16_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram251_run32 0 0 0 7 (103035995500932) false).map Grid.toRows)
private def box30328_16_gram251_left : Option (Grid 12) := box30328_16_gram251_leftRows.map Grid.ofRows
private theorem box30328_16_gram251_left_eq : splitChild? row30328Orientation.signs box30328_16_gram251_run32 0 0 0 7 (103035995500932) false = box30328_16_gram251_left := by decide +kernel

private def box30328_16_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram251_run32 0 0 0 7 (103035995500932) true).map Grid.toRows)
private def box30328_16_gram251_right : Option (Grid 12) := box30328_16_gram251_rightRows.map Grid.ofRows
private theorem box30328_16_gram251_right_eq : splitChild? row30328Orientation.signs box30328_16_gram251_run32 0 0 0 7 (103035995500932) true = box30328_16_gram251_right := by decide +kernel

private def box30328_16_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram251_left.bind (run row30328Orientation.signs 24 0x852082b68073865387628052653263b882b682538670637065205310321080738753607282a0b3705370317072507150))).map Grid.toRows)
private def box30328_16_gram252_run0 : Option (Grid 12) := box30328_16_gram252_run0Rows.map Grid.ofRows
private theorem box30328_16_gram252_run0_eq : (box30328_16_gram251_left.bind (run row30328Orientation.signs 24 0x852082b68073865387628052653263b882b682538670637065205310321080738753607282a0b3705370317072507150)) = box30328_16_gram252_run0 := by decide +kernel

private theorem box30328_16_gram252_run : box30328_16_gram251_left.bind (run row30328Orientation.signs 24 0x852082b68073865387628052653263b882b682538670637065205310321080738753607282a0b3705370317072507150) = box30328_16_gram252_run0 :=
  box30328_16_gram252_run0_eq

def box30328_16_gram252 : Tree 12 := .close 24 0x852082b68073865387628052653263b882b682538670637065205310321080738753607282a0b3705370317072507150
private theorem box30328_16_gram252_checked : box30328_16_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram251_left = true :=
  Tree.checkToFrom_close_eq box30328_16_gram252_run (by decide +kernel)

private def box30328_16_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram251_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram253_run0 : Option (Grid 12) := box30328_16_gram253_run0Rows.map Grid.ofRows
private theorem box30328_16_gram253_run0_eq : (box30328_16_gram251_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram253_run0 := by decide +kernel

private theorem box30328_16_gram253_run : box30328_16_gram251_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram253_run0 :=
  box30328_16_gram253_run0_eq

def box30328_16_gram253 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram253_checked : box30328_16_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram251_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram253_run (by decide +kernel)

def box30328_16_gram251 : Tree 12 := .split 33 0x3172b3a032a0a8b7a0b5b0a58073a853a372b052a05187b0a1b0b2a032a0a0b5b0a58073a372b052a05187b0a1b0b2a08230a0b5b0a58073a0515370327072502150 0 7 (103035995500932) box30328_16_gram252 box30328_16_gram253
private theorem box30328_16_gram251_checked : box30328_16_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram250_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram251_run box30328_16_gram251_left_eq box30328_16_gram251_right_eq box30328_16_gram252_checked box30328_16_gram253_checked

private def box30328_16_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram250_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram254_run0 : Option (Grid 12) := box30328_16_gram254_run0Rows.map Grid.ofRows
private theorem box30328_16_gram254_run0_eq : (box30328_16_gram250_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram254_run0 := by decide +kernel

private theorem box30328_16_gram254_run : box30328_16_gram250_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram254_run0 :=
  box30328_16_gram254_run0_eq

def box30328_16_gram254 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram254_checked : box30328_16_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram250_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram254_run (by decide +kernel)

def box30328_16_gram250 : Tree 12 := .split 11 0x71a5a1b072b56372b052b2a03270a0b5b0a5ba75b052 0 5 (172297390731938) box30328_16_gram251 box30328_16_gram254
private theorem box30328_16_gram250_checked : box30328_16_gram250.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram248_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram250_run box30328_16_gram250_left_eq box30328_16_gram250_right_eq box30328_16_gram251_checked box30328_16_gram254_checked

def box30328_16_gram248 : Tree 12 := .split 7 0xb27171a5a073a172725071507230 5 7 (-185323202973695) box30328_16_gram249 box30328_16_gram250
private theorem box30328_16_gram248_checked : box30328_16_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram240_right = true :=
  Tree.checkToFrom_split_eq box30328_16_gram248_run box30328_16_gram248_left_eq box30328_16_gram248_right_eq box30328_16_gram249_checked box30328_16_gram250_checked

def box30328_16_gram240 : Tree 12 := .split 2 0x61202150 0 7 (91492429629098) box30328_16_gram241 box30328_16_gram248
private theorem box30328_16_gram240_checked : box30328_16_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram239_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram240_run box30328_16_gram240_left_eq box30328_16_gram240_right_eq box30328_16_gram241_checked box30328_16_gram248_checked

private def box30328_16_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram239_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_16_gram255_run0 : Option (Grid 12) := box30328_16_gram255_run0Rows.map Grid.ofRows
private theorem box30328_16_gram255_run0_eq : (box30328_16_gram239_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_16_gram255_run0 := by decide +kernel

private theorem box30328_16_gram255_run : box30328_16_gram239_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_16_gram255_run0 :=
  box30328_16_gram255_run0_eq

def box30328_16_gram255 : Tree 12 := .close 1 0x7150
private theorem box30328_16_gram255_checked : box30328_16_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram239_right = true :=
  Tree.checkToFrom_close_eq box30328_16_gram255_run (by decide +kernel)

def box30328_16_gram239 : Tree 12 := .split 0 0x0 0 5 (183840956603773) box30328_16_gram240 box30328_16_gram255
theorem box30328_16_gram239_checked : box30328_16_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_16_gram238_left = true :=
  Tree.checkToFrom_split_eq box30328_16_gram239_run box30328_16_gram239_left_eq box30328_16_gram239_right_eq box30328_16_gram240_checked box30328_16_gram255_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
