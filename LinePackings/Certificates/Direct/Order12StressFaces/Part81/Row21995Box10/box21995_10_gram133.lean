module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_10_gram133_run : box21995_10_gram132_left.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram132_left :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram132_left

private def box21995_10_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram132_left 0 0 1 11 (97985283427431) false).map Grid.toRows)
private def box21995_10_gram133_left : Option (Grid 12) := box21995_10_gram133_leftRows.map Grid.ofRows
private theorem box21995_10_gram133_left_eq : splitChild? row21995Orientation.signs box21995_10_gram132_left 0 0 1 11 (97985283427431) false = box21995_10_gram133_left := by decide +kernel

private def box21995_10_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram132_left 0 0 1 11 (97985283427431) true).map Grid.toRows)
private def box21995_10_gram133_right : Option (Grid 12) := box21995_10_gram133_rightRows.map Grid.ofRows
private theorem box21995_10_gram133_right_eq : splitChild? row21995Orientation.signs box21995_10_gram132_left 0 0 1 11 (97985283427431) true = box21995_10_gram133_right := by decide +kernel

private def box21995_10_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram133_left.bind (run row21995Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box21995_10_gram134_run0 : Option (Grid 12) := box21995_10_gram134_run0Rows.map Grid.ofRows
private theorem box21995_10_gram134_run0_eq : (box21995_10_gram133_left.bind (run row21995Orientation.signs 1 0x85b1)) = box21995_10_gram134_run0 := by decide +kernel

private theorem box21995_10_gram134_run : box21995_10_gram133_left.bind (run row21995Orientation.signs 1 0x85b1) = box21995_10_gram134_run0 :=
  box21995_10_gram134_run0_eq

private def box21995_10_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram134_run0 0 0 0 5 (191736188476295) false).map Grid.toRows)
private def box21995_10_gram134_left : Option (Grid 12) := box21995_10_gram134_leftRows.map Grid.ofRows
private theorem box21995_10_gram134_left_eq : splitChild? row21995Orientation.signs box21995_10_gram134_run0 0 0 0 5 (191736188476295) false = box21995_10_gram134_left := by decide +kernel

private def box21995_10_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram134_run0 0 0 0 5 (191736188476295) true).map Grid.toRows)
private def box21995_10_gram134_right : Option (Grid 12) := box21995_10_gram134_rightRows.map Grid.ofRows
private theorem box21995_10_gram134_right_eq : splitChild? row21995Orientation.signs box21995_10_gram134_run0 0 0 0 5 (191736188476295) true = box21995_10_gram134_right := by decide +kernel

private def box21995_10_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram134_left.bind (run row21995Orientation.signs 14 0xa3b89083a8b27120321098b3825380537032b351b251325021505310))).map Grid.toRows)
private def box21995_10_gram135_run0 : Option (Grid 12) := box21995_10_gram135_run0Rows.map Grid.ofRows
private theorem box21995_10_gram135_run0_eq : (box21995_10_gram134_left.bind (run row21995Orientation.signs 14 0xa3b89083a8b27120321098b3825380537032b351b251325021505310)) = box21995_10_gram135_run0 := by decide +kernel

private theorem box21995_10_gram135_run : box21995_10_gram134_left.bind (run row21995Orientation.signs 14 0xa3b89083a8b27120321098b3825380537032b351b251325021505310) = box21995_10_gram135_run0 :=
  box21995_10_gram135_run0_eq

private def box21995_10_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram135_run0 0 0 1 11 (95155300175001) false).map Grid.toRows)
private def box21995_10_gram135_left : Option (Grid 12) := box21995_10_gram135_leftRows.map Grid.ofRows
private theorem box21995_10_gram135_left_eq : splitChild? row21995Orientation.signs box21995_10_gram135_run0 0 0 1 11 (95155300175001) false = box21995_10_gram135_left := by decide +kernel

private def box21995_10_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram135_run0 0 0 1 11 (95155300175001) true).map Grid.toRows)
private def box21995_10_gram135_right : Option (Grid 12) := box21995_10_gram135_rightRows.map Grid.ofRows
private theorem box21995_10_gram135_right_eq : splitChild? row21995Orientation.signs box21995_10_gram135_run0 0 0 1 11 (95155300175001) true = box21995_10_gram135_right := by decide +kernel

private def box21995_10_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram135_left.bind (run row21995Orientation.signs 32 0xa751a531712071baa3b8a187219671a461a4a16461b27532a8b1a5b174b1b4a1b781b721a6b091b0b69074ba71baa1b87385a164a0b39283908361b2b7327532a0b1a891a6b0a1b091b0b690b460a3b8a1b57385a16498b3a5b3a0b39083a8b261b27532a6b0b690b310a3b8738598b3a0b38253a8b2a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram136_run0 : Option (Grid 12) := box21995_10_gram136_run0Rows.map Grid.ofRows
private theorem box21995_10_gram136_run0_eq : (box21995_10_gram135_left.bind (run row21995Orientation.signs 32 0xa751a531712071baa3b8a187219671a461a4a16461b27532a8b1a5b174b1b4a1b781b721a6b091b0b69074ba71baa1b87385a164a0b39283908361b2b7327532a0b1a891a6b0a1b091b0b690b460a3b8a1b57385a16498b3a5b3a0b39083a8b261b27532a6b0b690b310a3b8738598b3a0b38253a8b2a0b285b1b351b251b051)) = box21995_10_gram136_run0 := by decide +kernel

private def box21995_10_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram136_run0.bind (run row21995Orientation.signs 32 0xa751a531712071baa3b8a187219671a461a4a16461b27532a8b1a5b174b1b4a1b781b721a6b091b0b69074ba71baa1b87385a164a0b39283908361b2b7327532))).map Grid.toRows)
private def box21995_10_gram136_run32 : Option (Grid 12) := box21995_10_gram136_run32Rows.map Grid.ofRows
private theorem box21995_10_gram136_run32_eq : (box21995_10_gram136_run0.bind (run row21995Orientation.signs 32 0xa751a531712071baa3b8a187219671a461a4a16461b27532a8b1a5b174b1b4a1b781b721a6b091b0b69074ba71baa1b87385a164a0b39283908361b2b7327532)) = box21995_10_gram136_run32 := by decide +kernel

private theorem box21995_10_gram136_run : box21995_10_gram135_left.bind (run row21995Orientation.signs 64 0xa751a531712071baa3b8a187219671a461a4a16461b27532a8b1a5b174b1b4a1b781b721a6b091b0b69074ba71baa1b87385a164a0b39283908361b2b7327532a0b1a891a6b0a1b091b0b690b460a3b8a1b57385a16498b3a5b3a0b39083a8b261b27532a6b0b690b310a3b8738598b3a0b38253a8b2a0b285b1b351b251b051) = box21995_10_gram136_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0xa751a531712071baa3b8a187219671a461a4a16461b27532a8b1a5b174b1b4a1b781b721a6b091b0b69074ba71baa1b87385a164a0b39283908361b2b7327532a0b1a891a6b0a1b091b0b690b460a3b8a1b57385a16498b3a5b3a0b39083a8b261b27532a6b0b690b310a3b8738598b3a0b38253a8b2a0b285b1b351b251b051 box21995_10_gram136_run0_eq (box21995_10_gram136_run32_eq)

def box21995_10_gram136 : Tree 12 := .close 64 0xa751a531712071baa3b8a187219671a461a4a16461b27532a8b1a5b174b1b4a1b781b721a6b091b0b69074ba71baa1b87385a164a0b39283908361b2b7327532a0b1a891a6b0a1b091b0b690b460a3b8a1b57385a16498b3a5b3a0b39083a8b261b27532a6b0b690b310a3b8738598b3a0b38253a8b2a0b285b1b351b251b051
private theorem box21995_10_gram136_checked : box21995_10_gram136.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram135_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram136_run (by decide +kernel)

private def box21995_10_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram135_right.bind (run row21995Orientation.signs 32 0xb7a1b75171baa1b8a16461b2b7327532a132a2b1a891b781a6b0a3b0a1b091b0b69071baa3b87385a164a0b39083b732753285b1a0b1a891a091a6b08130a3b87385a16498b3a0b380b3a8b261b2a6b091b0b690b310a3b8a0b38253a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram137_run0 : Option (Grid 12) := box21995_10_gram137_run0Rows.map Grid.ofRows
private theorem box21995_10_gram137_run0_eq : (box21995_10_gram135_right.bind (run row21995Orientation.signs 32 0xb7a1b75171baa1b8a16461b2b7327532a132a2b1a891b781a6b0a3b0a1b091b0b69071baa3b87385a164a0b39083b732753285b1a0b1a891a091a6b08130a3b87385a16498b3a0b380b3a8b261b2a6b091b0b690b310a3b8a0b38253a0b285b1b351b251b051)) = box21995_10_gram137_run0 := by decide +kernel

private def box21995_10_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram137_run0.bind (run row21995Orientation.signs 19 0xb7a1b75171baa1b8a16461b2b7327532a132a2b1a891b781a6b0a3b0a1b091b0b69071baa3b8))).map Grid.toRows)
private def box21995_10_gram137_run32 : Option (Grid 12) := box21995_10_gram137_run32Rows.map Grid.ofRows
private theorem box21995_10_gram137_run32_eq : (box21995_10_gram137_run0.bind (run row21995Orientation.signs 19 0xb7a1b75171baa1b8a16461b2b7327532a132a2b1a891b781a6b0a3b0a1b091b0b69071baa3b8)) = box21995_10_gram137_run32 := by decide +kernel

private theorem box21995_10_gram137_run : box21995_10_gram135_right.bind (run row21995Orientation.signs 51 0xb7a1b75171baa1b8a16461b2b7327532a132a2b1a891b781a6b0a3b0a1b091b0b69071baa3b87385a164a0b39083b732753285b1a0b1a891a091a6b08130a3b87385a16498b3a0b380b3a8b261b2a6b091b0b690b310a3b8a0b38253a0b285b1b351b251b051) = box21995_10_gram137_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0xb7a1b75171baa1b8a16461b2b7327532a132a2b1a891b781a6b0a3b0a1b091b0b69071baa3b87385a164a0b39083b732753285b1a0b1a891a091a6b08130a3b87385a16498b3a0b380b3a8b261b2a6b091b0b690b310a3b8a0b38253a0b285b1b351b251b051 box21995_10_gram137_run0_eq (box21995_10_gram137_run32_eq)

def box21995_10_gram137 : Tree 12 := .close 51 0xb7a1b75171baa1b8a16461b2b7327532a132a2b1a891b781a6b0a3b0a1b091b0b69071baa3b87385a164a0b39083b732753285b1a0b1a891a091a6b08130a3b87385a16498b3a0b380b3a8b261b2a6b091b0b690b310a3b8a0b38253a0b285b1b351b251b051
private theorem box21995_10_gram137_checked : box21995_10_gram137.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram135_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram137_run (by decide +kernel)

def box21995_10_gram135 : Tree 12 := .split 14 0xa3b89083a8b27120321098b3825380537032b351b251325021505310 1 11 (95155300175001) box21995_10_gram136 box21995_10_gram137
private theorem box21995_10_gram135_checked : box21995_10_gram135.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram134_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram135_run box21995_10_gram135_left_eq box21995_10_gram135_right_eq box21995_10_gram136_checked box21995_10_gram137_checked

private def box21995_10_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram134_right.bind (run row21995Orientation.signs 21 0xa6b0b690a3b8a0b39083a8b271203210a3b898b382538053a8b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram138_run0 : Option (Grid 12) := box21995_10_gram138_run0Rows.map Grid.ofRows
private theorem box21995_10_gram138_run0_eq : (box21995_10_gram134_right.bind (run row21995Orientation.signs 21 0xa6b0b690a3b8a0b39083a8b271203210a3b898b382538053a8b2a0b27032b351b251b051325021505310)) = box21995_10_gram138_run0 := by decide +kernel

private theorem box21995_10_gram138_run : box21995_10_gram134_right.bind (run row21995Orientation.signs 21 0xa6b0b690a3b8a0b39083a8b271203210a3b898b382538053a8b2a0b27032b351b251b051325021505310) = box21995_10_gram138_run0 :=
  box21995_10_gram138_run0_eq

private def box21995_10_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram138_run0 0 0 1 11 (95155300175001) false).map Grid.toRows)
private def box21995_10_gram138_left : Option (Grid 12) := box21995_10_gram138_leftRows.map Grid.ofRows
private theorem box21995_10_gram138_left_eq : splitChild? row21995Orientation.signs box21995_10_gram138_run0 0 0 1 11 (95155300175001) false = box21995_10_gram138_left := by decide +kernel

private def box21995_10_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram138_run0 0 0 1 11 (95155300175001) true).map Grid.toRows)
private def box21995_10_gram138_right : Option (Grid 12) := box21995_10_gram138_rightRows.map Grid.ofRows
private theorem box21995_10_gram138_right_eq : splitChild? row21995Orientation.signs box21995_10_gram138_run0 0 0 1 11 (95155300175001) true = box21995_10_gram138_right := by decide +kernel

private def box21995_10_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram138_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a16461b2b762a891a6b091b0b690a094a16498b3a0b39083a0b140b1a6b0a1b0b4a0b690b4609460b310a3b8a1b5a16498b3a5b3a2b3a0b3a8b261b2a0b240b1b781b351b251b051b460))).map Grid.toRows)
private def box21995_10_gram139_run0 : Option (Grid 12) := box21995_10_gram139_run0Rows.map Grid.ofRows
private theorem box21995_10_gram139_run0_eq : (box21995_10_gram138_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a16461b2b762a891a6b091b0b690a094a16498b3a0b39083a0b140b1a6b0a1b0b4a0b690b4609460b310a3b8a1b5a16498b3a5b3a2b3a0b3a8b261b2a0b240b1b781b351b251b051b460)) = box21995_10_gram139_run0 := by decide +kernel

private def box21995_10_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram139_run0.bind (run row21995Orientation.signs 12 0xa072a0b1a271a23171baa3b8a1b8a16461b2b762a891a6b0))).map Grid.toRows)
private def box21995_10_gram139_run32 : Option (Grid 12) := box21995_10_gram139_run32Rows.map Grid.ofRows
private theorem box21995_10_gram139_run32_eq : (box21995_10_gram139_run0.bind (run row21995Orientation.signs 12 0xa072a0b1a271a23171baa3b8a1b8a16461b2b762a891a6b0)) = box21995_10_gram139_run32 := by decide +kernel

private theorem box21995_10_gram139_run : box21995_10_gram138_left.bind (run row21995Orientation.signs 44 0xa072a0b1a271a23171baa3b8a1b8a16461b2b762a891a6b091b0b690a094a16498b3a0b39083a0b140b1a6b0a1b0b4a0b690b4609460b310a3b8a1b5a16498b3a5b3a2b3a0b3a8b261b2a0b240b1b781b351b251b051b460) = box21995_10_gram139_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xa072a0b1a271a23171baa3b8a1b8a16461b2b762a891a6b091b0b690a094a16498b3a0b39083a0b140b1a6b0a1b0b4a0b690b4609460b310a3b8a1b5a16498b3a5b3a2b3a0b3a8b261b2a0b240b1b781b351b251b051b460 box21995_10_gram139_run0_eq (box21995_10_gram139_run32_eq)

def box21995_10_gram139 : Tree 12 := .close 44 0xa072a0b1a271a23171baa3b8a1b8a16461b2b762a891a6b091b0b690a094a16498b3a0b39083a0b140b1a6b0a1b0b4a0b690b4609460b310a3b8a1b5a16498b3a5b3a2b3a0b3a8b261b2a0b240b1b781b351b251b051b460
private theorem box21995_10_gram139_checked : box21995_10_gram139.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram138_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram139_run (by decide +kernel)

private def box21995_10_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram138_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a287a16461b2a891a6b0a1b091b0b690a164a0b3908361b2b762a0b1a6b0b690a3b8a1b5a16498b3a5b39083a8b261b2b732a6b0b690b310738598b3a0b38253a0b285b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram140_run0 : Option (Grid 12) := box21995_10_gram140_run0Rows.map Grid.ofRows
private theorem box21995_10_gram140_run0_eq : (box21995_10_gram138_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a287a16461b2a891a6b0a1b091b0b690a164a0b3908361b2b762a0b1a6b0b690a3b8a1b5a16498b3a5b39083a8b261b2b732a6b0b690b310738598b3a0b38253a0b285b1b351b251b051)) = box21995_10_gram140_run0 := by decide +kernel

private def box21995_10_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram140_run0.bind (run row21995Orientation.signs 10 0xa271a23171baa3b8a1b8a287a16461b2a891a6b0))).map Grid.toRows)
private def box21995_10_gram140_run32 : Option (Grid 12) := box21995_10_gram140_run32Rows.map Grid.ofRows
private theorem box21995_10_gram140_run32_eq : (box21995_10_gram140_run0.bind (run row21995Orientation.signs 10 0xa271a23171baa3b8a1b8a287a16461b2a891a6b0)) = box21995_10_gram140_run32 := by decide +kernel

private theorem box21995_10_gram140_run : box21995_10_gram138_right.bind (run row21995Orientation.signs 42 0xa271a23171baa3b8a1b8a287a16461b2a891a6b0a1b091b0b690a164a0b3908361b2b762a0b1a6b0b690a3b8a1b5a16498b3a5b39083a8b261b2b732a6b0b690b310738598b3a0b38253a0b285b1b351b251b051) = box21995_10_gram140_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xa271a23171baa3b8a1b8a287a16461b2a891a6b0a1b091b0b690a164a0b3908361b2b762a0b1a6b0b690a3b8a1b5a16498b3a5b39083a8b261b2b732a6b0b690b310738598b3a0b38253a0b285b1b351b251b051 box21995_10_gram140_run0_eq (box21995_10_gram140_run32_eq)

def box21995_10_gram140 : Tree 12 := .close 42 0xa271a23171baa3b8a1b8a287a16461b2a891a6b0a1b091b0b690a164a0b3908361b2b762a0b1a6b0b690a3b8a1b5a16498b3a5b39083a8b261b2b732a6b0b690b310738598b3a0b38253a0b285b1b351b251b051
private theorem box21995_10_gram140_checked : box21995_10_gram140.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram138_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram140_run (by decide +kernel)

def box21995_10_gram138 : Tree 12 := .split 21 0xa6b0b690a3b8a0b39083a8b271203210a3b898b382538053a8b2a0b27032b351b251b051325021505310 1 11 (95155300175001) box21995_10_gram139 box21995_10_gram140
private theorem box21995_10_gram138_checked : box21995_10_gram138.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram134_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram138_run box21995_10_gram138_left_eq box21995_10_gram138_right_eq box21995_10_gram139_checked box21995_10_gram140_checked

def box21995_10_gram134 : Tree 12 := .split 1 0x85b1 0 5 (191736188476295) box21995_10_gram135 box21995_10_gram138
private theorem box21995_10_gram134_checked : box21995_10_gram134.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram133_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram134_run box21995_10_gram134_left_eq box21995_10_gram134_right_eq box21995_10_gram135_checked box21995_10_gram138_checked

private def box21995_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram133_right.bind (run row21995Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box21995_10_gram141_run0 : Option (Grid 12) := box21995_10_gram141_run0Rows.map Grid.ofRows
private theorem box21995_10_gram141_run0_eq : (box21995_10_gram133_right.bind (run row21995Orientation.signs 1 0x85b1)) = box21995_10_gram141_run0 := by decide +kernel

private theorem box21995_10_gram141_run : box21995_10_gram133_right.bind (run row21995Orientation.signs 1 0x85b1) = box21995_10_gram141_run0 :=
  box21995_10_gram141_run0_eq

private def box21995_10_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram141_run0 0 0 0 5 (191736188476295) false).map Grid.toRows)
private def box21995_10_gram141_left : Option (Grid 12) := box21995_10_gram141_leftRows.map Grid.ofRows
private theorem box21995_10_gram141_left_eq : splitChild? row21995Orientation.signs box21995_10_gram141_run0 0 0 0 5 (191736188476295) false = box21995_10_gram141_left := by decide +kernel

private def box21995_10_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram141_run0 0 0 0 5 (191736188476295) true).map Grid.toRows)
private def box21995_10_gram141_right : Option (Grid 12) := box21995_10_gram141_rightRows.map Grid.ofRows
private theorem box21995_10_gram141_right_eq : splitChild? row21995Orientation.signs box21995_10_gram141_run0 0 0 0 5 (191736188476295) true = box21995_10_gram141_right := by decide +kernel

private def box21995_10_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram141_left.bind (run row21995Orientation.signs 17 0xb690908370527532703271203210738598b3825380537032b351b051325021505310))).map Grid.toRows)
private def box21995_10_gram142_run0 : Option (Grid 12) := box21995_10_gram142_run0Rows.map Grid.ofRows
private theorem box21995_10_gram142_run0_eq : (box21995_10_gram141_left.bind (run row21995Orientation.signs 17 0xb690908370527532703271203210738598b3825380537032b351b051325021505310)) = box21995_10_gram142_run0 := by decide +kernel

private theorem box21995_10_gram142_run : box21995_10_gram141_left.bind (run row21995Orientation.signs 17 0xb690908370527532703271203210738598b3825380537032b351b051325021505310) = box21995_10_gram142_run0 :=
  box21995_10_gram142_run0_eq

private def box21995_10_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram142_run0 0 0 1 11 (100815266679861) false).map Grid.toRows)
private def box21995_10_gram142_left : Option (Grid 12) := box21995_10_gram142_leftRows.map Grid.ofRows
private theorem box21995_10_gram142_left_eq : splitChild? row21995Orientation.signs box21995_10_gram142_run0 0 0 1 11 (100815266679861) false = box21995_10_gram142_left := by decide +kernel

private def box21995_10_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram142_run0 0 0 1 11 (100815266679861) true).map Grid.toRows)
private def box21995_10_gram142_right : Option (Grid 12) := box21995_10_gram142_rightRows.map Grid.ofRows
private theorem box21995_10_gram142_right_eq : splitChild? row21995Orientation.signs box21995_10_gram142_run0 0 0 1 11 (100815266679861) true = box21995_10_gram142_right := by decide +kernel

private def box21995_10_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram142_left.bind (run row21995Orientation.signs 32 0xb1a771a4a16474b1b781b721a6b0b4a0b46074ba71baa187a087a16461b2b732a0b140b1a891a6b0a1b091b0b690b46071baa1b57385a164a5b3a0b3908361b260b2b732753285b140b1a091a6b091b0b690b4608130a3b8a0877385a16498b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram143_run0 : Option (Grid 12) := box21995_10_gram143_run0Rows.map Grid.ofRows
private theorem box21995_10_gram143_run0_eq : (box21995_10_gram142_left.bind (run row21995Orientation.signs 32 0xb1a771a4a16474b1b781b721a6b0b4a0b46074ba71baa187a087a16461b2b732a0b140b1a891a6b0a1b091b0b690b46071baa1b57385a164a5b3a0b3908361b260b2b732753285b140b1a091a6b091b0b690b4608130a3b8a0877385a16498b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051)) = box21995_10_gram143_run0 := by decide +kernel

private def box21995_10_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram143_run0.bind (run row21995Orientation.signs 32 0xb1a771a4a16474b1b781b721a6b0b4a0b46074ba71baa187a087a16461b2b732a0b140b1a891a6b0a1b091b0b690b46071baa1b57385a164a5b3a0b3908361b260b2b732753285b140b1))).map Grid.toRows)
private def box21995_10_gram143_run32 : Option (Grid 12) := box21995_10_gram143_run32Rows.map Grid.ofRows
private theorem box21995_10_gram143_run32_eq : (box21995_10_gram143_run0.bind (run row21995Orientation.signs 32 0xb1a771a4a16474b1b781b721a6b0b4a0b46074ba71baa187a087a16461b2b732a0b140b1a891a6b0a1b091b0b690b46071baa1b57385a164a5b3a0b3908361b260b2b732753285b140b1)) = box21995_10_gram143_run32 := by decide +kernel

private def box21995_10_gram143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram143_run32.bind (run row21995Orientation.signs 5 0xb1a771a4a16474b1b781))).map Grid.toRows)
private def box21995_10_gram143_run64 : Option (Grid 12) := box21995_10_gram143_run64Rows.map Grid.ofRows
private theorem box21995_10_gram143_run64_eq : (box21995_10_gram143_run32.bind (run row21995Orientation.signs 5 0xb1a771a4a16474b1b781)) = box21995_10_gram143_run64 := by decide +kernel

private theorem box21995_10_gram143_run : box21995_10_gram142_left.bind (run row21995Orientation.signs 69 0xb1a771a4a16474b1b781b721a6b0b4a0b46074ba71baa187a087a16461b2b732a0b140b1a891a6b0a1b091b0b690b46071baa1b57385a164a5b3a0b3908361b260b2b732753285b140b1a091a6b091b0b690b4608130a3b8a0877385a16498b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051) = box21995_10_gram143_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0xb1a771a4a16474b1b781b721a6b0b4a0b46074ba71baa187a087a16461b2b732a0b140b1a891a6b0a1b091b0b690b46071baa1b57385a164a5b3a0b3908361b260b2b732753285b140b1a091a6b091b0b690b4608130a3b8a0877385a16498b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051 box21995_10_gram143_run0_eq (run_from_eq row21995Orientation.signs 32 5 0xb1a771a4a16474b1b781b721a6b0b4a0b46074ba71baa187a087a16461b2b732a0b140b1a891a6b0a1b091b0b690b46071baa1b57385a164a5b3a0b3908361b260b2b732753285b140b1 box21995_10_gram143_run32_eq (box21995_10_gram143_run64_eq))

def box21995_10_gram143 : Tree 12 := .close 69 0xb1a771a4a16474b1b781b721a6b0b4a0b46074ba71baa187a087a16461b2b732a0b140b1a891a6b0a1b091b0b690b46071baa1b57385a164a5b3a0b3908361b260b2b732753285b140b1a091a6b091b0b690b4608130a3b8a0877385a16498b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051
private theorem box21995_10_gram143_checked : box21995_10_gram143.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram142_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram143_run (by decide +kernel)

private def box21995_10_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram142_right.bind (run row21995Orientation.signs 32 0xb1a771a4a1647451b721a6b074ba71baa187a087a16461b2b73254b1a0b1a891b781a6b091b0b690b46071baa087a1b57385a164a5b39083a8b261b260b2b732753240b1a091a6b091b0b690b460a3b8a0877385a16498b385b382b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram144_run0 : Option (Grid 12) := box21995_10_gram144_run0Rows.map Grid.ofRows
private theorem box21995_10_gram144_run0_eq : (box21995_10_gram142_right.bind (run row21995Orientation.signs 32 0xb1a771a4a1647451b721a6b074ba71baa187a087a16461b2b73254b1a0b1a891b781a6b091b0b690b46071baa087a1b57385a164a5b39083a8b261b260b2b732753240b1a091a6b091b0b690b460a3b8a0877385a16498b385b382b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051)) = box21995_10_gram144_run0 := by decide +kernel

private def box21995_10_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram144_run0.bind (run row21995Orientation.signs 32 0xb1a771a4a1647451b721a6b074ba71baa187a087a16461b2b73254b1a0b1a891b781a6b091b0b690b46071baa087a1b57385a164a5b39083a8b261b260b2b732753240b1a091))).map Grid.toRows)
private def box21995_10_gram144_run32 : Option (Grid 12) := box21995_10_gram144_run32Rows.map Grid.ofRows
private theorem box21995_10_gram144_run32_eq : (box21995_10_gram144_run0.bind (run row21995Orientation.signs 32 0xb1a771a4a1647451b721a6b074ba71baa187a087a16461b2b73254b1a0b1a891b781a6b091b0b690b46071baa087a1b57385a164a5b39083a8b261b260b2b732753240b1a091)) = box21995_10_gram144_run32 := by decide +kernel

private def box21995_10_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram144_run32.bind (run row21995Orientation.signs 3 0xb1a771a4a164))).map Grid.toRows)
private def box21995_10_gram144_run64 : Option (Grid 12) := box21995_10_gram144_run64Rows.map Grid.ofRows
private theorem box21995_10_gram144_run64_eq : (box21995_10_gram144_run32.bind (run row21995Orientation.signs 3 0xb1a771a4a164)) = box21995_10_gram144_run64 := by decide +kernel

private theorem box21995_10_gram144_run : box21995_10_gram142_right.bind (run row21995Orientation.signs 67 0xb1a771a4a1647451b721a6b074ba71baa187a087a16461b2b73254b1a0b1a891b781a6b091b0b690b46071baa087a1b57385a164a5b39083a8b261b260b2b732753240b1a091a6b091b0b690b460a3b8a0877385a16498b385b382b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051) = box21995_10_gram144_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0xb1a771a4a1647451b721a6b074ba71baa187a087a16461b2b73254b1a0b1a891b781a6b091b0b690b46071baa087a1b57385a164a5b39083a8b261b260b2b732753240b1a091a6b091b0b690b460a3b8a0877385a16498b385b382b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051 box21995_10_gram144_run0_eq (run_from_eq row21995Orientation.signs 32 3 0xb1a771a4a1647451b721a6b074ba71baa187a087a16461b2b73254b1a0b1a891b781a6b091b0b690b46071baa087a1b57385a164a5b39083a8b261b260b2b732753240b1a091 box21995_10_gram144_run32_eq (box21995_10_gram144_run64_eq))

def box21995_10_gram144 : Tree 12 := .close 67 0xb1a771a4a1647451b721a6b074ba71baa187a087a16461b2b73254b1a0b1a891b781a6b091b0b690b46071baa087a1b57385a164a5b39083a8b261b260b2b732753240b1a091a6b091b0b690b460a3b8a0877385a16498b385b382b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051
private theorem box21995_10_gram144_checked : box21995_10_gram144.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram142_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram144_run (by decide +kernel)

def box21995_10_gram142 : Tree 12 := .split 17 0xb690908370527532703271203210738598b3825380537032b351b051325021505310 1 11 (100815266679861) box21995_10_gram143 box21995_10_gram144
private theorem box21995_10_gram142_checked : box21995_10_gram142.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram141_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram142_run box21995_10_gram142_left_eq box21995_10_gram142_right_eq box21995_10_gram143_checked box21995_10_gram144_checked

private def box21995_10_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram141_right.bind (run row21995Orientation.signs 16 0xb690a3b89083a8b27120321098b3825380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram145_run0 : Option (Grid 12) := box21995_10_gram145_run0Rows.map Grid.ofRows
private theorem box21995_10_gram145_run0_eq : (box21995_10_gram141_right.bind (run row21995Orientation.signs 16 0xb690a3b89083a8b27120321098b3825380537032b351b251b051325021505310)) = box21995_10_gram145_run0 := by decide +kernel

private theorem box21995_10_gram145_run : box21995_10_gram141_right.bind (run row21995Orientation.signs 16 0xb690a3b89083a8b27120321098b3825380537032b351b251b051325021505310) = box21995_10_gram145_run0 :=
  box21995_10_gram145_run0_eq

private def box21995_10_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram145_run0 0 0 1 11 (100815266679861) false).map Grid.toRows)
private def box21995_10_gram145_left : Option (Grid 12) := box21995_10_gram145_leftRows.map Grid.ofRows
private theorem box21995_10_gram145_left_eq : splitChild? row21995Orientation.signs box21995_10_gram145_run0 0 0 1 11 (100815266679861) false = box21995_10_gram145_left := by decide +kernel

private def box21995_10_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram145_run0 0 0 1 11 (100815266679861) true).map Grid.toRows)
private def box21995_10_gram145_right : Option (Grid 12) := box21995_10_gram145_rightRows.map Grid.ofRows
private theorem box21995_10_gram145_right_eq : splitChild? row21995Orientation.signs box21995_10_gram145_run0 0 0 1 11 (100815266679861) true = box21995_10_gram145_right := by decide +kernel

private def box21995_10_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram145_left.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1a271b4a0b46071baa18771a4a164a2b3a0b361b2b762765274b140b1a891a6b0a1b091b0b4a0b690b46074baa3b8a094a164a0b39083a8b2a0b1a0914091a6b091b0b690b4609460a3b8a1b5a16498b3a5b382b3a0b39083a8b265b261b260b2b73240b1a6b0b690b460b310a3b8738598b382b3a0b3a8b2a0b260b2b76285b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_10_gram146_run0 : Option (Grid 12) := box21995_10_gram146_run0Rows.map Grid.ofRows
private theorem box21995_10_gram146_run0_eq : (box21995_10_gram145_left.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1a271b4a0b46071baa18771a4a164a2b3a0b361b2b762765274b140b1a891a6b0a1b091b0b4a0b690b46074baa3b8a094a164a0b39083a8b2a0b1a0914091a6b091b0b690b4609460a3b8a1b5a16498b3a5b382b3a0b39083a8b265b261b260b2b73240b1a6b0b690b460b310a3b8738598b382b3a0b3a8b2a0b260b2b76285b140b1b351b251b051b460)) = box21995_10_gram146_run0 := by decide +kernel

private def box21995_10_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram146_run0.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1a271b4a0b46071baa18771a4a164a2b3a0b361b2b762765274b140b1a891a6b0a1b091b0b4a0b690b46074baa3b8a094a164a0b39083a8b2a0b1a0914091a6b091b0b690b4609460a3b8))).map Grid.toRows)
private def box21995_10_gram146_run32 : Option (Grid 12) := box21995_10_gram146_run32Rows.map Grid.ofRows
private theorem box21995_10_gram146_run32_eq : (box21995_10_gram146_run0.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1a271b4a0b46071baa18771a4a164a2b3a0b361b2b762765274b140b1a891a6b0a1b091b0b4a0b690b46074baa3b8a094a164a0b39083a8b2a0b1a0914091a6b091b0b690b4609460a3b8)) = box21995_10_gram146_run32 := by decide +kernel

private def box21995_10_gram146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram146_run32.bind (run row21995Orientation.signs 9 0xb0a4a072a2b140b1a271b4a0b46071baa187))).map Grid.toRows)
private def box21995_10_gram146_run64 : Option (Grid 12) := box21995_10_gram146_run64Rows.map Grid.ofRows
private theorem box21995_10_gram146_run64_eq : (box21995_10_gram146_run32.bind (run row21995Orientation.signs 9 0xb0a4a072a2b140b1a271b4a0b46071baa187)) = box21995_10_gram146_run64 := by decide +kernel

private theorem box21995_10_gram146_run : box21995_10_gram145_left.bind (run row21995Orientation.signs 73 0xb0a4a072a2b140b1a271b4a0b46071baa18771a4a164a2b3a0b361b2b762765274b140b1a891a6b0a1b091b0b4a0b690b46074baa3b8a094a164a0b39083a8b2a0b1a0914091a6b091b0b690b4609460a3b8a1b5a16498b3a5b382b3a0b39083a8b265b261b260b2b73240b1a6b0b690b460b310a3b8738598b382b3a0b3a8b2a0b260b2b76285b140b1b351b251b051b460) = box21995_10_gram146_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0xb0a4a072a2b140b1a271b4a0b46071baa18771a4a164a2b3a0b361b2b762765274b140b1a891a6b0a1b091b0b4a0b690b46074baa3b8a094a164a0b39083a8b2a0b1a0914091a6b091b0b690b4609460a3b8a1b5a16498b3a5b382b3a0b39083a8b265b261b260b2b73240b1a6b0b690b460b310a3b8738598b382b3a0b3a8b2a0b260b2b76285b140b1b351b251b051b460 box21995_10_gram146_run0_eq (run_from_eq row21995Orientation.signs 32 9 0xb0a4a072a2b140b1a271b4a0b46071baa18771a4a164a2b3a0b361b2b762765274b140b1a891a6b0a1b091b0b4a0b690b46074baa3b8a094a164a0b39083a8b2a0b1a0914091a6b091b0b690b4609460a3b8 box21995_10_gram146_run32_eq (box21995_10_gram146_run64_eq))

def box21995_10_gram146 : Tree 12 := .close 73 0xb0a4a072a2b140b1a271b4a0b46071baa18771a4a164a2b3a0b361b2b762765274b140b1a891a6b0a1b091b0b4a0b690b46074baa3b8a094a164a0b39083a8b2a0b1a0914091a6b091b0b690b4609460a3b8a1b5a16498b3a5b382b3a0b39083a8b265b261b260b2b73240b1a6b0b690b460b310a3b8738598b382b3a0b3a8b2a0b260b2b76285b140b1b351b251b051b460
private theorem box21995_10_gram146_checked : box21995_10_gram146.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram145_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram146_run (by decide +kernel)

private def box21995_10_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram145_right.bind (run row21995Orientation.signs 32 0x712071ba21a7219671a461a4a1649283a13274b1a2b1b781a2718271b721a3b0a1b0a69071baa3b8a18771a4a194a094a164a2b3a0b361b2b762765274b140b1a891a091a6b091b0b4a0b690b460946074baa3b8a1b5a164a5b3a0b39083a8b240b1a6b0b690b460a3b898b382b3a0b39083a8b265b261b260b2b73240b1b690b460b720b310a3b8738598b382b3a0b260b285b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_10_gram147_run0 : Option (Grid 12) := box21995_10_gram147_run0Rows.map Grid.ofRows
private theorem box21995_10_gram147_run0_eq : (box21995_10_gram145_right.bind (run row21995Orientation.signs 32 0x712071ba21a7219671a461a4a1649283a13274b1a2b1b781a2718271b721a3b0a1b0a69071baa3b8a18771a4a194a094a164a2b3a0b361b2b762765274b140b1a891a091a6b091b0b4a0b690b460946074baa3b8a1b5a164a5b3a0b39083a8b240b1a6b0b690b460a3b898b382b3a0b39083a8b265b261b260b2b73240b1b690b460b720b310a3b8738598b382b3a0b260b285b140b1b351b251b051b460)) = box21995_10_gram147_run0 := by decide +kernel

private def box21995_10_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram147_run0.bind (run row21995Orientation.signs 32 0x712071ba21a7219671a461a4a1649283a13274b1a2b1b781a2718271b721a3b0a1b0a69071baa3b8a18771a4a194a094a164a2b3a0b361b2b762765274b140b1a891a091a6b091b0b4a0b690b460946074baa3b8a1b5a164a5b3a0b39083))).map Grid.toRows)
private def box21995_10_gram147_run32 : Option (Grid 12) := box21995_10_gram147_run32Rows.map Grid.ofRows
private theorem box21995_10_gram147_run32_eq : (box21995_10_gram147_run0.bind (run row21995Orientation.signs 32 0x712071ba21a7219671a461a4a1649283a13274b1a2b1b781a2718271b721a3b0a1b0a69071baa3b8a18771a4a194a094a164a2b3a0b361b2b762765274b140b1a891a091a6b091b0b4a0b690b460946074baa3b8a1b5a164a5b3a0b39083)) = box21995_10_gram147_run32 := by decide +kernel

private def box21995_10_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram147_run32.bind (run row21995Orientation.signs 15 0x712071ba21a7219671a461a4a1649283a13274b1a2b1b781a2718271b721))).map Grid.toRows)
private def box21995_10_gram147_run64 : Option (Grid 12) := box21995_10_gram147_run64Rows.map Grid.ofRows
private theorem box21995_10_gram147_run64_eq : (box21995_10_gram147_run32.bind (run row21995Orientation.signs 15 0x712071ba21a7219671a461a4a1649283a13274b1a2b1b781a2718271b721)) = box21995_10_gram147_run64 := by decide +kernel

private theorem box21995_10_gram147_run : box21995_10_gram145_right.bind (run row21995Orientation.signs 79 0x712071ba21a7219671a461a4a1649283a13274b1a2b1b781a2718271b721a3b0a1b0a69071baa3b8a18771a4a194a094a164a2b3a0b361b2b762765274b140b1a891a091a6b091b0b4a0b690b460946074baa3b8a1b5a164a5b3a0b39083a8b240b1a6b0b690b460a3b898b382b3a0b39083a8b265b261b260b2b73240b1b690b460b720b310a3b8738598b382b3a0b260b285b140b1b351b251b051b460) = box21995_10_gram147_run64 :=
  run_from_eq row21995Orientation.signs 32 47 0x712071ba21a7219671a461a4a1649283a13274b1a2b1b781a2718271b721a3b0a1b0a69071baa3b8a18771a4a194a094a164a2b3a0b361b2b762765274b140b1a891a091a6b091b0b4a0b690b460946074baa3b8a1b5a164a5b3a0b39083a8b240b1a6b0b690b460a3b898b382b3a0b39083a8b265b261b260b2b73240b1b690b460b720b310a3b8738598b382b3a0b260b285b140b1b351b251b051b460 box21995_10_gram147_run0_eq (run_from_eq row21995Orientation.signs 32 15 0x712071ba21a7219671a461a4a1649283a13274b1a2b1b781a2718271b721a3b0a1b0a69071baa3b8a18771a4a194a094a164a2b3a0b361b2b762765274b140b1a891a091a6b091b0b4a0b690b460946074baa3b8a1b5a164a5b3a0b39083 box21995_10_gram147_run32_eq (box21995_10_gram147_run64_eq))

def box21995_10_gram147 : Tree 12 := .close 79 0x712071ba21a7219671a461a4a1649283a13274b1a2b1b781a2718271b721a3b0a1b0a69071baa3b8a18771a4a194a094a164a2b3a0b361b2b762765274b140b1a891a091a6b091b0b4a0b690b460946074baa3b8a1b5a164a5b3a0b39083a8b240b1a6b0b690b460a3b898b382b3a0b39083a8b265b261b260b2b73240b1b690b460b720b310a3b8738598b382b3a0b260b285b140b1b351b251b051b460
private theorem box21995_10_gram147_checked : box21995_10_gram147.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram145_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram147_run (by decide +kernel)

def box21995_10_gram145 : Tree 12 := .split 16 0xb690a3b89083a8b27120321098b3825380537032b351b251b051325021505310 1 11 (100815266679861) box21995_10_gram146 box21995_10_gram147
private theorem box21995_10_gram145_checked : box21995_10_gram145.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram141_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram145_run box21995_10_gram145_left_eq box21995_10_gram145_right_eq box21995_10_gram146_checked box21995_10_gram147_checked

def box21995_10_gram141 : Tree 12 := .split 1 0x85b1 0 5 (191736188476295) box21995_10_gram142 box21995_10_gram145
private theorem box21995_10_gram141_checked : box21995_10_gram141.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram133_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram141_run box21995_10_gram141_left_eq box21995_10_gram141_right_eq box21995_10_gram142_checked box21995_10_gram145_checked

def box21995_10_gram133 : Tree 12 := .split 0 0x0 1 11 (97985283427431) box21995_10_gram134 box21995_10_gram141
theorem box21995_10_gram133_checked : box21995_10_gram133.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram132_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram133_run box21995_10_gram133_left_eq box21995_10_gram133_right_eq box21995_10_gram134_checked box21995_10_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
