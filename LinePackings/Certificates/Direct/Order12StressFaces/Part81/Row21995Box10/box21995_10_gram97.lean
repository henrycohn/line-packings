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
private def box21995_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram89_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
private def box21995_10_gram97_run0 : Option (Grid 12) := box21995_10_gram97_run0Rows.map Grid.ofRows
private theorem box21995_10_gram97_run0_eq : (box21995_10_gram89_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_10_gram97_run0 := by decide +kernel

private theorem box21995_10_gram97_run : box21995_10_gram89_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_10_gram97_run0 :=
  box21995_10_gram97_run0_eq

private def box21995_10_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram97_run0 0 0 1 11 (97985283427431) false).map Grid.toRows)
private def box21995_10_gram97_left : Option (Grid 12) := box21995_10_gram97_leftRows.map Grid.ofRows
private theorem box21995_10_gram97_left_eq : splitChild? row21995Orientation.signs box21995_10_gram97_run0 0 0 1 11 (97985283427431) false = box21995_10_gram97_left := by decide +kernel

private def box21995_10_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram97_run0 0 0 1 11 (97985283427431) true).map Grid.toRows)
private def box21995_10_gram97_right : Option (Grid 12) := box21995_10_gram97_rightRows.map Grid.ofRows
private theorem box21995_10_gram97_right_eq : splitChild? row21995Orientation.signs box21995_10_gram97_run0 0 0 1 11 (97985283427431) true = box21995_10_gram97_right := by decide +kernel

private def box21995_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram97_left.bind (run row21995Orientation.signs 2 0x738585b1))).map Grid.toRows)
private def box21995_10_gram98_run0 : Option (Grid 12) := box21995_10_gram98_run0Rows.map Grid.ofRows
private theorem box21995_10_gram98_run0_eq : (box21995_10_gram97_left.bind (run row21995Orientation.signs 2 0x738585b1)) = box21995_10_gram98_run0 := by decide +kernel

private theorem box21995_10_gram98_run : box21995_10_gram97_left.bind (run row21995Orientation.signs 2 0x738585b1) = box21995_10_gram98_run0 :=
  box21995_10_gram98_run0_eq

private def box21995_10_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram98_run0 0 0 0 5 (180992528717309) false).map Grid.toRows)
private def box21995_10_gram98_left : Option (Grid 12) := box21995_10_gram98_leftRows.map Grid.ofRows
private theorem box21995_10_gram98_left_eq : splitChild? row21995Orientation.signs box21995_10_gram98_run0 0 0 0 5 (180992528717309) false = box21995_10_gram98_left := by decide +kernel

private def box21995_10_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram98_run0 0 0 0 5 (180992528717309) true).map Grid.toRows)
private def box21995_10_gram98_right : Option (Grid 12) := box21995_10_gram98_rightRows.map Grid.ofRows
private theorem box21995_10_gram98_right_eq : splitChild? row21995Orientation.signs box21995_10_gram98_run0 0 0 0 5 (180992528717309) true = box21995_10_gram98_right := by decide +kernel

private def box21995_10_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram98_left.bind (run row21995Orientation.signs 32 0xb781b75171baa1b771b5a164b781b751a6b071baa087a16480537053b7327532713285b1a0b1a6b0a8b7a0877385a164815380537053b732753285b1a0b1a091a6b0a8b7a187a0877385a16481538053b732753285b1a091b781a6b0a8b7a0877385a16481538053705361b2b7327532713285b1a6b091b0b690a8b7a08773859083815380537053a8b2b732753285b1b781738598b382538153713285b17120b3103210738581537053a0b2b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram99_run0 : Option (Grid 12) := box21995_10_gram99_run0Rows.map Grid.ofRows
private theorem box21995_10_gram99_run0_eq : (box21995_10_gram98_left.bind (run row21995Orientation.signs 32 0xb781b75171baa1b771b5a164b781b751a6b071baa087a16480537053b7327532713285b1a0b1a6b0a8b7a0877385a164815380537053b732753285b1a0b1a091a6b0a8b7a187a0877385a16481538053b732753285b1a091b781a6b0a8b7a0877385a16481538053705361b2b7327532713285b1a6b091b0b690a8b7a08773859083815380537053a8b2b732753285b1b781738598b382538153713285b17120b3103210738581537053a0b2b7327532b351b251b051325021505310)) = box21995_10_gram99_run0 := by decide +kernel

private def box21995_10_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram99_run0.bind (run row21995Orientation.signs 32 0xb781b75171baa1b771b5a164b781b751a6b071baa087a16480537053b7327532713285b1a0b1a6b0a8b7a0877385a164815380537053b732753285b1a0b1a091a6b0a8b7a187a0877385a16481538053b732753285b1a091b781a6b0a8b7a0877385a16481538053705361b2b7327532713285b1a6b091b0b690a8b7))).map Grid.toRows)
private def box21995_10_gram99_run32 : Option (Grid 12) := box21995_10_gram99_run32Rows.map Grid.ofRows
private theorem box21995_10_gram99_run32_eq : (box21995_10_gram99_run0.bind (run row21995Orientation.signs 32 0xb781b75171baa1b771b5a164b781b751a6b071baa087a16480537053b7327532713285b1a0b1a6b0a8b7a0877385a164815380537053b732753285b1a0b1a091a6b0a8b7a187a0877385a16481538053b732753285b1a091b781a6b0a8b7a0877385a16481538053705361b2b7327532713285b1a6b091b0b690a8b7)) = box21995_10_gram99_run32 := by decide +kernel

private def box21995_10_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram99_run32.bind (run row21995Orientation.signs 30 0xb781b75171baa1b771b5a164b781b751a6b071baa087a16480537053b7327532713285b1a0b1a6b0a8b7a0877385a164815380537053b732753285b1))).map Grid.toRows)
private def box21995_10_gram99_run64 : Option (Grid 12) := box21995_10_gram99_run64Rows.map Grid.ofRows
private theorem box21995_10_gram99_run64_eq : (box21995_10_gram99_run32.bind (run row21995Orientation.signs 30 0xb781b75171baa1b771b5a164b781b751a6b071baa087a16480537053b7327532713285b1a0b1a6b0a8b7a0877385a164815380537053b732753285b1)) = box21995_10_gram99_run64 := by decide +kernel

private theorem box21995_10_gram99_run : box21995_10_gram98_left.bind (run row21995Orientation.signs 94 0xb781b75171baa1b771b5a164b781b751a6b071baa087a16480537053b7327532713285b1a0b1a6b0a8b7a0877385a164815380537053b732753285b1a0b1a091a6b0a8b7a187a0877385a16481538053b732753285b1a091b781a6b0a8b7a0877385a16481538053705361b2b7327532713285b1a6b091b0b690a8b7a08773859083815380537053a8b2b732753285b1b781738598b382538153713285b17120b3103210738581537053a0b2b7327532b351b251b051325021505310) = box21995_10_gram99_run64 :=
  run_from_eq row21995Orientation.signs 32 62 0xb781b75171baa1b771b5a164b781b751a6b071baa087a16480537053b7327532713285b1a0b1a6b0a8b7a0877385a164815380537053b732753285b1a0b1a091a6b0a8b7a187a0877385a16481538053b732753285b1a091b781a6b0a8b7a0877385a16481538053705361b2b7327532713285b1a6b091b0b690a8b7a08773859083815380537053a8b2b732753285b1b781738598b382538153713285b17120b3103210738581537053a0b2b7327532b351b251b051325021505310 box21995_10_gram99_run0_eq (run_from_eq row21995Orientation.signs 32 30 0xb781b75171baa1b771b5a164b781b751a6b071baa087a16480537053b7327532713285b1a0b1a6b0a8b7a0877385a164815380537053b732753285b1a0b1a091a6b0a8b7a187a0877385a16481538053b732753285b1a091b781a6b0a8b7a0877385a16481538053705361b2b7327532713285b1a6b091b0b690a8b7 box21995_10_gram99_run32_eq (box21995_10_gram99_run64_eq))

def box21995_10_gram99 : Tree 12 := .close 94 0xb781b75171baa1b771b5a164b781b751a6b071baa087a16480537053b7327532713285b1a0b1a6b0a8b7a0877385a164815380537053b732753285b1a0b1a091a6b0a8b7a187a0877385a16481538053b732753285b1a091b781a6b0a8b7a0877385a16481538053705361b2b7327532713285b1a6b091b0b690a8b7a08773859083815380537053a8b2b732753285b1b781738598b382538153713285b17120b3103210738581537053a0b2b7327532b351b251b051325021505310
private theorem box21995_10_gram99_checked : box21995_10_gram99.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram98_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram99_run (by decide +kernel)

private def box21995_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram98_right.bind (run row21995Orientation.signs 17 0x70527532713273859083753271203210738598b3805370537532b351325021505310))).map Grid.toRows)
private def box21995_10_gram100_run0 : Option (Grid 12) := box21995_10_gram100_run0Rows.map Grid.ofRows
private theorem box21995_10_gram100_run0_eq : (box21995_10_gram98_right.bind (run row21995Orientation.signs 17 0x70527532713273859083753271203210738598b3805370537532b351325021505310)) = box21995_10_gram100_run0 := by decide +kernel

private theorem box21995_10_gram100_run : box21995_10_gram98_right.bind (run row21995Orientation.signs 17 0x70527532713273859083753271203210738598b3805370537532b351325021505310) = box21995_10_gram100_run0 :=
  box21995_10_gram100_run0_eq

private def box21995_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram100_run0 0 0 1 11 (95155300175001) false).map Grid.toRows)
private def box21995_10_gram100_left : Option (Grid 12) := box21995_10_gram100_leftRows.map Grid.ofRows
private theorem box21995_10_gram100_left_eq : splitChild? row21995Orientation.signs box21995_10_gram100_run0 0 0 1 11 (95155300175001) false = box21995_10_gram100_left := by decide +kernel

private def box21995_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram100_run0 0 0 1 11 (95155300175001) true).map Grid.toRows)
private def box21995_10_gram100_right : Option (Grid 12) := box21995_10_gram100_rightRows.map Grid.ofRows
private theorem box21995_10_gram100_right_eq : splitChild? row21995Orientation.signs box21995_10_gram100_run0 0 0 1 11 (95155300175001) true = box21995_10_gram100_right := by decide +kernel

private def box21995_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram100_left.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2713274b1b4a1b781b721a6b0b690b46074ba71baa1b8a187a0877385a1649083705361b2b732753285b1a0b1a891a091a6b091b0b690b460813071baa187a0877385a16498b380b3908361b2b732753285b1a6b0b690b310a087738598b380b38153a8b2a0b285b182b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram101_run0 : Option (Grid 12) := box21995_10_gram101_run0Rows.map Grid.ofRows
private theorem box21995_10_gram101_run0_eq : (box21995_10_gram100_left.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2713274b1b4a1b781b721a6b0b690b46074ba71baa1b8a187a0877385a1649083705361b2b732753285b1a0b1a891a091a6b091b0b690b460813071baa187a0877385a16498b380b3908361b2b732753285b1a6b0b690b310a087738598b380b38153a8b2a0b285b182b1b351b251b051)) = box21995_10_gram101_run0 := by decide +kernel

private def box21995_10_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram101_run0.bind (run row21995Orientation.signs 28 0xb1a771a4a16461b2713274b1b4a1b781b721a6b0b690b46074ba71baa1b8a187a0877385a1649083705361b2b732753285b1a0b1a891a091))).map Grid.toRows)
private def box21995_10_gram101_run32 : Option (Grid 12) := box21995_10_gram101_run32Rows.map Grid.ofRows
private theorem box21995_10_gram101_run32_eq : (box21995_10_gram101_run0.bind (run row21995Orientation.signs 28 0xb1a771a4a16461b2713274b1b4a1b781b721a6b0b690b46074ba71baa1b8a187a0877385a1649083705361b2b732753285b1a0b1a891a091)) = box21995_10_gram101_run32 := by decide +kernel

private theorem box21995_10_gram101_run : box21995_10_gram100_left.bind (run row21995Orientation.signs 60 0xb1a771a4a16461b2713274b1b4a1b781b721a6b0b690b46074ba71baa1b8a187a0877385a1649083705361b2b732753285b1a0b1a891a091a6b091b0b690b460813071baa187a0877385a16498b380b3908361b2b732753285b1a6b0b690b310a087738598b380b38153a8b2a0b285b182b1b351b251b051) = box21995_10_gram101_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xb1a771a4a16461b2713274b1b4a1b781b721a6b0b690b46074ba71baa1b8a187a0877385a1649083705361b2b732753285b1a0b1a891a091a6b091b0b690b460813071baa187a0877385a16498b380b3908361b2b732753285b1a6b0b690b310a087738598b380b38153a8b2a0b285b182b1b351b251b051 box21995_10_gram101_run0_eq (box21995_10_gram101_run32_eq)

def box21995_10_gram101 : Tree 12 := .close 60 0xb1a771a4a16461b2713274b1b4a1b781b721a6b0b690b46074ba71baa1b8a187a0877385a1649083705361b2b732753285b1a0b1a891a091a6b091b0b690b460813071baa187a0877385a16498b380b3908361b2b732753285b1a6b0b690b310a087738598b380b38153a8b2a0b285b182b1b351b251b051
private theorem box21995_10_gram101_checked : box21995_10_gram101.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram100_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram101_run (by decide +kernel)

private def box21995_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram100_right.bind (run row21995Orientation.signs 32 0x71baa16461b2b7327132b781a6b0b69071baa0877385a16490837053b732753285b1a0b1a891a091a6b091b0b6908130a187a0877385a16498b380b3908361b2753285b1a6b0b690b310a087738598b380b38153a8b2a0b285b182b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram102_run0 : Option (Grid 12) := box21995_10_gram102_run0Rows.map Grid.ofRows
private theorem box21995_10_gram102_run0_eq : (box21995_10_gram100_right.bind (run row21995Orientation.signs 32 0x71baa16461b2b7327132b781a6b0b69071baa0877385a16490837053b732753285b1a0b1a891a091a6b091b0b6908130a187a0877385a16498b380b3908361b2753285b1a6b0b690b310a087738598b380b38153a8b2a0b285b182b1b351b251b051)) = box21995_10_gram102_run0 := by decide +kernel

private def box21995_10_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram102_run0.bind (run row21995Orientation.signs 17 0x71baa16461b2b7327132b781a6b0b69071baa0877385a16490837053b732753285b1))).map Grid.toRows)
private def box21995_10_gram102_run32 : Option (Grid 12) := box21995_10_gram102_run32Rows.map Grid.ofRows
private theorem box21995_10_gram102_run32_eq : (box21995_10_gram102_run0.bind (run row21995Orientation.signs 17 0x71baa16461b2b7327132b781a6b0b69071baa0877385a16490837053b732753285b1)) = box21995_10_gram102_run32 := by decide +kernel

private theorem box21995_10_gram102_run : box21995_10_gram100_right.bind (run row21995Orientation.signs 49 0x71baa16461b2b7327132b781a6b0b69071baa0877385a16490837053b732753285b1a0b1a891a091a6b091b0b6908130a187a0877385a16498b380b3908361b2753285b1a6b0b690b310a087738598b380b38153a8b2a0b285b182b1b351b251b051) = box21995_10_gram102_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x71baa16461b2b7327132b781a6b0b69071baa0877385a16490837053b732753285b1a0b1a891a091a6b091b0b6908130a187a0877385a16498b380b3908361b2753285b1a6b0b690b310a087738598b380b38153a8b2a0b285b182b1b351b251b051 box21995_10_gram102_run0_eq (box21995_10_gram102_run32_eq)

def box21995_10_gram102 : Tree 12 := .close 49 0x71baa16461b2b7327132b781a6b0b69071baa0877385a16490837053b732753285b1a0b1a891a091a6b091b0b6908130a187a0877385a16498b380b3908361b2753285b1a6b0b690b310a087738598b380b38153a8b2a0b285b182b1b351b251b051
private theorem box21995_10_gram102_checked : box21995_10_gram102.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram100_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram102_run (by decide +kernel)

def box21995_10_gram100 : Tree 12 := .split 17 0x70527532713273859083753271203210738598b3805370537532b351325021505310 1 11 (95155300175001) box21995_10_gram101 box21995_10_gram102
private theorem box21995_10_gram100_checked : box21995_10_gram100.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram98_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram100_run box21995_10_gram100_left_eq box21995_10_gram100_right_eq box21995_10_gram101_checked box21995_10_gram102_checked

def box21995_10_gram98 : Tree 12 := .split 2 0x738585b1 0 5 (180992528717309) box21995_10_gram99 box21995_10_gram100
private theorem box21995_10_gram98_checked : box21995_10_gram98.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram97_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram98_run box21995_10_gram98_left_eq box21995_10_gram98_right_eq box21995_10_gram99_checked box21995_10_gram100_checked

private def box21995_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram97_right.bind (run row21995Orientation.signs 2 0x738585b1))).map Grid.toRows)
private def box21995_10_gram103_run0 : Option (Grid 12) := box21995_10_gram103_run0Rows.map Grid.ofRows
private theorem box21995_10_gram103_run0_eq : (box21995_10_gram97_right.bind (run row21995Orientation.signs 2 0x738585b1)) = box21995_10_gram103_run0 := by decide +kernel

private theorem box21995_10_gram103_run : box21995_10_gram97_right.bind (run row21995Orientation.signs 2 0x738585b1) = box21995_10_gram103_run0 :=
  box21995_10_gram103_run0_eq

private def box21995_10_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram103_run0 0 0 0 5 (180992528717309) false).map Grid.toRows)
private def box21995_10_gram103_left : Option (Grid 12) := box21995_10_gram103_leftRows.map Grid.ofRows
private theorem box21995_10_gram103_left_eq : splitChild? row21995Orientation.signs box21995_10_gram103_run0 0 0 0 5 (180992528717309) false = box21995_10_gram103_left := by decide +kernel

private def box21995_10_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram103_run0 0 0 0 5 (180992528717309) true).map Grid.toRows)
private def box21995_10_gram103_right : Option (Grid 12) := box21995_10_gram103_rightRows.map Grid.ofRows
private theorem box21995_10_gram103_right_eq : splitChild? row21995Orientation.signs box21995_10_gram103_run0 0 0 0 5 (180992528717309) true = box21995_10_gram103_right := by decide +kernel

private def box21995_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram103_left.bind (run row21995Orientation.signs 27 0xa8b773858153b732753285b1b781b6907385815360b2b7327532713285b1b69071203210738581537532b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram104_run0 : Option (Grid 12) := box21995_10_gram104_run0Rows.map Grid.ofRows
private theorem box21995_10_gram104_run0_eq : (box21995_10_gram103_left.bind (run row21995Orientation.signs 27 0xa8b773858153b732753285b1b781b6907385815360b2b7327532713285b1b69071203210738581537532b351b251b051325021505310)) = box21995_10_gram104_run0 := by decide +kernel

private theorem box21995_10_gram104_run : box21995_10_gram103_left.bind (run row21995Orientation.signs 27 0xa8b773858153b732753285b1b781b6907385815360b2b7327532713285b1b69071203210738581537532b351b251b051325021505310) = box21995_10_gram104_run0 :=
  box21995_10_gram104_run0_eq

private def box21995_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram104_run0 0 0 1 11 (100815266679861) false).map Grid.toRows)
private def box21995_10_gram104_left : Option (Grid 12) := box21995_10_gram104_leftRows.map Grid.ofRows
private theorem box21995_10_gram104_left_eq : splitChild? row21995Orientation.signs box21995_10_gram104_run0 0 0 1 11 (100815266679861) false = box21995_10_gram104_left := by decide +kernel

private def box21995_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram104_run0 0 0 1 11 (100815266679861) true).map Grid.toRows)
private def box21995_10_gram104_right : Option (Grid 12) := box21995_10_gram104_rightRows.map Grid.ofRows
private theorem box21995_10_gram104_right_eq : splitChild? row21995Orientation.signs box21995_10_gram104_run0 0 0 1 11 (100815266679861) true = box21995_10_gram104_right := by decide +kernel

private def box21995_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram104_left.bind (run row21995Orientation.signs 32 0xa174a16461b2713274b1b781b471b751a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b174b1a0b1a891a091b7817051a6b091b0b690b460813071baa0877385a16498b380b3908361b2b7327532713285b1a6b0b690b310a8b7a187a087738598b380b381537053a8b2a0b260b2b732753285b182b1b781b351b251b051))).map Grid.toRows)
private def box21995_10_gram105_run0 : Option (Grid 12) := box21995_10_gram105_run0Rows.map Grid.ofRows
private theorem box21995_10_gram105_run0_eq : (box21995_10_gram104_left.bind (run row21995Orientation.signs 32 0xa174a16461b2713274b1b781b471b751a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b174b1a0b1a891a091b7817051a6b091b0b690b460813071baa0877385a16498b380b3908361b2b7327532713285b1a6b0b690b310a8b7a187a087738598b380b381537053a8b2a0b260b2b732753285b182b1b781b351b251b051)) = box21995_10_gram105_run0 := by decide +kernel

private def box21995_10_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram105_run0.bind (run row21995Orientation.signs 32 0xa174a16461b2713274b1b781b471b751a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b174b1a0b1a891a091b7817051a6b091b0b690b460813071baa087))).map Grid.toRows)
private def box21995_10_gram105_run32 : Option (Grid 12) := box21995_10_gram105_run32Rows.map Grid.ofRows
private theorem box21995_10_gram105_run32_eq : (box21995_10_gram105_run0.bind (run row21995Orientation.signs 32 0xa174a16461b2713274b1b781b471b751a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b174b1a0b1a891a091b7817051a6b091b0b690b460813071baa087)) = box21995_10_gram105_run32 := by decide +kernel

private def box21995_10_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram105_run32.bind (run row21995Orientation.signs 5 0xa174a16461b2713274b1))).map Grid.toRows)
private def box21995_10_gram105_run64 : Option (Grid 12) := box21995_10_gram105_run64Rows.map Grid.ofRows
private theorem box21995_10_gram105_run64_eq : (box21995_10_gram105_run32.bind (run row21995Orientation.signs 5 0xa174a16461b2713274b1)) = box21995_10_gram105_run64 := by decide +kernel

private theorem box21995_10_gram105_run : box21995_10_gram104_left.bind (run row21995Orientation.signs 69 0xa174a16461b2713274b1b781b471b751a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b174b1a0b1a891a091b7817051a6b091b0b690b460813071baa0877385a16498b380b3908361b2b7327532713285b1a6b0b690b310a8b7a187a087738598b380b381537053a8b2a0b260b2b732753285b182b1b781b351b251b051) = box21995_10_gram105_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0xa174a16461b2713274b1b781b471b751a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b174b1a0b1a891a091b7817051a6b091b0b690b460813071baa0877385a16498b380b3908361b2b7327532713285b1a6b0b690b310a8b7a187a087738598b380b381537053a8b2a0b260b2b732753285b182b1b781b351b251b051 box21995_10_gram105_run0_eq (run_from_eq row21995Orientation.signs 32 5 0xa174a16461b2713274b1b781b471b751a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b174b1a0b1a891a091b7817051a6b091b0b690b460813071baa087 box21995_10_gram105_run32_eq (box21995_10_gram105_run64_eq))

def box21995_10_gram105 : Tree 12 := .close 69 0xa174a16461b2713274b1b781b471b751a6b0b4a0b690b46074ba71baa187a0877385a164908361b2b7327532713285b174b1a0b1a891a091b7817051a6b091b0b690b460813071baa0877385a16498b380b3908361b2b7327532713285b1a6b0b690b310a8b7a187a087738598b380b381537053a8b2a0b260b2b732753285b182b1b781b351b251b051
private theorem box21995_10_gram105_checked : box21995_10_gram105.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram104_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram105_run (by decide +kernel)

private def box21995_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram104_right.bind (run row21995Orientation.signs 32 0xb06460727642703242b140b1b471705176b0b690b46074ba71bab4a77385a164908361b2b7327532713285b174b1b7817021a6b0b690b460813074ba71baa0877385a16498b380b39083705361b260b2b7327532713285b1a6b0b690b460b310a087738598b380b381537053a0b260b2753285b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram106_run0 : Option (Grid 12) := box21995_10_gram106_run0Rows.map Grid.ofRows
private theorem box21995_10_gram106_run0_eq : (box21995_10_gram104_right.bind (run row21995Orientation.signs 32 0xb06460727642703242b140b1b471705176b0b690b46074ba71bab4a77385a164908361b2b7327532713285b174b1b7817021a6b0b690b460813074ba71baa0877385a16498b380b39083705361b260b2b7327532713285b1a6b0b690b460b310a087738598b380b381537053a0b260b2753285b1b351b251b051)) = box21995_10_gram106_run0 := by decide +kernel

private def box21995_10_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram106_run0.bind (run row21995Orientation.signs 29 0xb06460727642703242b140b1b471705176b0b690b46074ba71bab4a77385a164908361b2b7327532713285b174b1b7817021a6b0b690b4608130))).map Grid.toRows)
private def box21995_10_gram106_run32 : Option (Grid 12) := box21995_10_gram106_run32Rows.map Grid.ofRows
private theorem box21995_10_gram106_run32_eq : (box21995_10_gram106_run0.bind (run row21995Orientation.signs 29 0xb06460727642703242b140b1b471705176b0b690b46074ba71bab4a77385a164908361b2b7327532713285b174b1b7817021a6b0b690b4608130)) = box21995_10_gram106_run32 := by decide +kernel

private theorem box21995_10_gram106_run : box21995_10_gram104_right.bind (run row21995Orientation.signs 61 0xb06460727642703242b140b1b471705176b0b690b46074ba71bab4a77385a164908361b2b7327532713285b174b1b7817021a6b0b690b460813074ba71baa0877385a16498b380b39083705361b260b2b7327532713285b1a6b0b690b460b310a087738598b380b381537053a0b260b2753285b1b351b251b051) = box21995_10_gram106_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0xb06460727642703242b140b1b471705176b0b690b46074ba71bab4a77385a164908361b2b7327532713285b174b1b7817021a6b0b690b460813074ba71baa0877385a16498b380b39083705361b260b2b7327532713285b1a6b0b690b460b310a087738598b380b381537053a0b260b2753285b1b351b251b051 box21995_10_gram106_run0_eq (box21995_10_gram106_run32_eq)

def box21995_10_gram106 : Tree 12 := .close 61 0xb06460727642703242b140b1b471705176b0b690b46074ba71bab4a77385a164908361b2b7327532713285b174b1b7817021a6b0b690b460813074ba71baa0877385a16498b380b39083705361b260b2b7327532713285b1a6b0b690b460b310a087738598b380b381537053a0b260b2753285b1b351b251b051
private theorem box21995_10_gram106_checked : box21995_10_gram106.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram104_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram106_run (by decide +kernel)

def box21995_10_gram104 : Tree 12 := .split 27 0xa8b773858153b732753285b1b781b6907385815360b2b7327532713285b1b69071203210738581537532b351b251b051325021505310 1 11 (100815266679861) box21995_10_gram105 box21995_10_gram106
private theorem box21995_10_gram104_checked : box21995_10_gram104.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram103_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram104_run box21995_10_gram104_left_eq box21995_10_gram104_right_eq box21995_10_gram105_checked box21995_10_gram106_checked

private def box21995_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram103_right.bind (run row21995Orientation.signs 19 0x7385705275327385908375327132b69071203210738598b3825380537053b351b05121505310))).map Grid.toRows)
private def box21995_10_gram107_run0 : Option (Grid 12) := box21995_10_gram107_run0Rows.map Grid.ofRows
private theorem box21995_10_gram107_run0_eq : (box21995_10_gram103_right.bind (run row21995Orientation.signs 19 0x7385705275327385908375327132b69071203210738598b3825380537053b351b05121505310)) = box21995_10_gram107_run0 := by decide +kernel

private theorem box21995_10_gram107_run : box21995_10_gram103_right.bind (run row21995Orientation.signs 19 0x7385705275327385908375327132b69071203210738598b3825380537053b351b05121505310) = box21995_10_gram107_run0 :=
  box21995_10_gram107_run0_eq

private def box21995_10_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram107_run0 0 0 1 11 (100815266679861) false).map Grid.toRows)
private def box21995_10_gram107_left : Option (Grid 12) := box21995_10_gram107_leftRows.map Grid.ofRows
private theorem box21995_10_gram107_left_eq : splitChild? row21995Orientation.signs box21995_10_gram107_run0 0 0 1 11 (100815266679861) false = box21995_10_gram107_left := by decide +kernel

private def box21995_10_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram107_run0 0 0 1 11 (100815266679861) true).map Grid.toRows)
private def box21995_10_gram107_right : Option (Grid 12) := box21995_10_gram107_rightRows.map Grid.ofRows
private theorem box21995_10_gram107_right_eq : splitChild? row21995Orientation.signs box21995_10_gram107_run0 0 0 1 11 (100815266679861) true = box21995_10_gram107_right := by decide +kernel

private def box21995_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram107_left.bind (run row21995Orientation.signs 32 0xa18771b571a4a1647532813274b1b4a1a891b7818271a6b0b46074ba71baa1b8a187a0877385a16461b2b7327532a0b1a8917051a6b091b0b690b46071baa187a0877385a1649083a8b261b2b732753285b1a091a6b091b0b6908130a0877385a16498b382b380b39083a8b261b2753285b1a6b0b6908130b310a08798b382b380b3a8b2a0b260b282b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram108_run0 : Option (Grid 12) := box21995_10_gram108_run0Rows.map Grid.ofRows
private theorem box21995_10_gram108_run0_eq : (box21995_10_gram107_left.bind (run row21995Orientation.signs 32 0xa18771b571a4a1647532813274b1b4a1a891b7818271a6b0b46074ba71baa1b8a187a0877385a16461b2b7327532a0b1a8917051a6b091b0b690b46071baa187a0877385a1649083a8b261b2b732753285b1a091a6b091b0b6908130a0877385a16498b382b380b39083a8b261b2753285b1a6b0b6908130b310a08798b382b380b3a8b2a0b260b282b1b351b251b051)) = box21995_10_gram108_run0 := by decide +kernel

private def box21995_10_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram108_run0.bind (run row21995Orientation.signs 32 0xa18771b571a4a1647532813274b1b4a1a891b7818271a6b0b46074ba71baa1b8a187a0877385a16461b2b7327532a0b1a8917051a6b091b0b690b46071baa187a0877385a1649083a8b261b2b7327532))).map Grid.toRows)
private def box21995_10_gram108_run32 : Option (Grid 12) := box21995_10_gram108_run32Rows.map Grid.ofRows
private theorem box21995_10_gram108_run32_eq : (box21995_10_gram108_run0.bind (run row21995Orientation.signs 32 0xa18771b571a4a1647532813274b1b4a1a891b7818271a6b0b46074ba71baa1b8a187a0877385a16461b2b7327532a0b1a8917051a6b091b0b690b46071baa187a0877385a1649083a8b261b2b7327532)) = box21995_10_gram108_run32 := by decide +kernel

private def box21995_10_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram108_run32.bind (run row21995Orientation.signs 8 0xa18771b571a4a1647532813274b1b4a1))).map Grid.toRows)
private def box21995_10_gram108_run64 : Option (Grid 12) := box21995_10_gram108_run64Rows.map Grid.ofRows
private theorem box21995_10_gram108_run64_eq : (box21995_10_gram108_run32.bind (run row21995Orientation.signs 8 0xa18771b571a4a1647532813274b1b4a1)) = box21995_10_gram108_run64 := by decide +kernel

private theorem box21995_10_gram108_run : box21995_10_gram107_left.bind (run row21995Orientation.signs 72 0xa18771b571a4a1647532813274b1b4a1a891b7818271a6b0b46074ba71baa1b8a187a0877385a16461b2b7327532a0b1a8917051a6b091b0b690b46071baa187a0877385a1649083a8b261b2b732753285b1a091a6b091b0b6908130a0877385a16498b382b380b39083a8b261b2753285b1a6b0b6908130b310a08798b382b380b3a8b2a0b260b282b1b351b251b051) = box21995_10_gram108_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0xa18771b571a4a1647532813274b1b4a1a891b7818271a6b0b46074ba71baa1b8a187a0877385a16461b2b7327532a0b1a8917051a6b091b0b690b46071baa187a0877385a1649083a8b261b2b732753285b1a091a6b091b0b6908130a0877385a16498b382b380b39083a8b261b2753285b1a6b0b6908130b310a08798b382b380b3a8b2a0b260b282b1b351b251b051 box21995_10_gram108_run0_eq (run_from_eq row21995Orientation.signs 32 8 0xa18771b571a4a1647532813274b1b4a1a891b7818271a6b0b46074ba71baa1b8a187a0877385a16461b2b7327532a0b1a8917051a6b091b0b690b46071baa187a0877385a1649083a8b261b2b7327532 box21995_10_gram108_run32_eq (box21995_10_gram108_run64_eq))

def box21995_10_gram108 : Tree 12 := .close 72 0xa18771b571a4a1647532813274b1b4a1a891b7818271a6b0b46074ba71baa1b8a187a0877385a16461b2b7327532a0b1a8917051a6b091b0b690b46071baa187a0877385a1649083a8b261b2b732753285b1a091a6b091b0b6908130a0877385a16498b382b380b39083a8b261b2753285b1a6b0b6908130b310a08798b382b380b3a8b2a0b260b282b1b351b251b051
private theorem box21995_10_gram108_checked : box21995_10_gram108.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram107_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram108_run (by decide +kernel)

private def box21995_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram107_right.bind (run row21995Orientation.signs 32 0xb17571a4a174a16474b1b781b471b7517451a6b0b4a0b690b46074ba71baa1b8a8b7a187a087a16461b260b2b7327532713254b1a0b140b1a891a091b7817051a6b091b0b690b46071baa187a0877385a1649083a8b261b260b2b732753285b1a091a6b091b0b6908130a0877385a16498b385b382b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b2753285b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram109_run0 : Option (Grid 12) := box21995_10_gram109_run0Rows.map Grid.ofRows
private theorem box21995_10_gram109_run0_eq : (box21995_10_gram107_right.bind (run row21995Orientation.signs 32 0xb17571a4a174a16474b1b781b471b7517451a6b0b4a0b690b46074ba71baa1b8a8b7a187a087a16461b260b2b7327532713254b1a0b140b1a891a091b7817051a6b091b0b690b46071baa187a0877385a1649083a8b261b260b2b732753285b1a091a6b091b0b6908130a0877385a16498b385b382b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b2753285b1b351b251b051)) = box21995_10_gram109_run0 := by decide +kernel

private def box21995_10_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram109_run0.bind (run row21995Orientation.signs 32 0xb17571a4a174a16474b1b781b471b7517451a6b0b4a0b690b46074ba71baa1b8a8b7a187a087a16461b260b2b7327532713254b1a0b140b1a891a091b7817051a6b091b0b690b46071baa187a0877385a1649083a8b261b260b2b732753285b1a091))).map Grid.toRows)
private def box21995_10_gram109_run32 : Option (Grid 12) := box21995_10_gram109_run32Rows.map Grid.ofRows
private theorem box21995_10_gram109_run32_eq : (box21995_10_gram109_run0.bind (run row21995Orientation.signs 32 0xb17571a4a174a16474b1b781b471b7517451a6b0b4a0b690b46074ba71baa1b8a8b7a187a087a16461b260b2b7327532713254b1a0b140b1a891a091b7817051a6b091b0b690b46071baa187a0877385a1649083a8b261b260b2b732753285b1a091)) = box21995_10_gram109_run32 := by decide +kernel

private def box21995_10_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram109_run32.bind (run row21995Orientation.signs 17 0xb17571a4a174a16474b1b781b471b7517451a6b0b4a0b690b46074ba71baa1b8a8b7))).map Grid.toRows)
private def box21995_10_gram109_run64 : Option (Grid 12) := box21995_10_gram109_run64Rows.map Grid.ofRows
private theorem box21995_10_gram109_run64_eq : (box21995_10_gram109_run32.bind (run row21995Orientation.signs 17 0xb17571a4a174a16474b1b781b471b7517451a6b0b4a0b690b46074ba71baa1b8a8b7)) = box21995_10_gram109_run64 := by decide +kernel

private theorem box21995_10_gram109_run : box21995_10_gram107_right.bind (run row21995Orientation.signs 81 0xb17571a4a174a16474b1b781b471b7517451a6b0b4a0b690b46074ba71baa1b8a8b7a187a087a16461b260b2b7327532713254b1a0b140b1a891a091b7817051a6b091b0b690b46071baa187a0877385a1649083a8b261b260b2b732753285b1a091a6b091b0b6908130a0877385a16498b385b382b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b2753285b1b351b251b051) = box21995_10_gram109_run64 :=
  run_from_eq row21995Orientation.signs 32 49 0xb17571a4a174a16474b1b781b471b7517451a6b0b4a0b690b46074ba71baa1b8a8b7a187a087a16461b260b2b7327532713254b1a0b140b1a891a091b7817051a6b091b0b690b46071baa187a0877385a1649083a8b261b260b2b732753285b1a091a6b091b0b6908130a0877385a16498b385b382b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b2753285b1b351b251b051 box21995_10_gram109_run0_eq (run_from_eq row21995Orientation.signs 32 17 0xb17571a4a174a16474b1b781b471b7517451a6b0b4a0b690b46074ba71baa1b8a8b7a187a087a16461b260b2b7327532713254b1a0b140b1a891a091b7817051a6b091b0b690b46071baa187a0877385a1649083a8b261b260b2b732753285b1a091 box21995_10_gram109_run32_eq (box21995_10_gram109_run64_eq))

def box21995_10_gram109 : Tree 12 := .close 81 0xb17571a4a174a16474b1b781b471b7517451a6b0b4a0b690b46074ba71baa1b8a8b7a187a087a16461b260b2b7327532713254b1a0b140b1a891a091b7817051a6b091b0b690b46071baa187a0877385a1649083a8b261b260b2b732753285b1a091a6b091b0b6908130a0877385a16498b385b382b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b2753285b1b351b251b051
private theorem box21995_10_gram109_checked : box21995_10_gram109.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram107_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram109_run (by decide +kernel)

def box21995_10_gram107 : Tree 12 := .split 19 0x7385705275327385908375327132b69071203210738598b3825380537053b351b05121505310 1 11 (100815266679861) box21995_10_gram108 box21995_10_gram109
private theorem box21995_10_gram107_checked : box21995_10_gram107.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram103_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram107_run box21995_10_gram107_left_eq box21995_10_gram107_right_eq box21995_10_gram108_checked box21995_10_gram109_checked

def box21995_10_gram103 : Tree 12 := .split 2 0x738585b1 0 5 (180992528717309) box21995_10_gram104 box21995_10_gram107
private theorem box21995_10_gram103_checked : box21995_10_gram103.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram97_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram103_run box21995_10_gram103_left_eq box21995_10_gram103_right_eq box21995_10_gram104_checked box21995_10_gram107_checked

def box21995_10_gram97 : Tree 12 := .split 1 0x5310 1 11 (97985283427431) box21995_10_gram98 box21995_10_gram103
theorem box21995_10_gram97_checked : box21995_10_gram97.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram89_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram97_run box21995_10_gram97_left_eq box21995_10_gram97_right_eq box21995_10_gram98_checked box21995_10_gram103_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
