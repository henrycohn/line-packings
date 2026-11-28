module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_13_gram156_run : box21995_13_gram155_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram155_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram155_left

private def box21995_13_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram155_left 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box21995_13_gram156_left : Option (Grid 12) := box21995_13_gram156_leftRows.map Grid.ofRows
private theorem box21995_13_gram156_left_eq : splitChild? row21995Orientation.signs box21995_13_gram155_left 0 0 0 5 (182108026146858) false = box21995_13_gram156_left := by decide +kernel

private def box21995_13_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram155_left 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box21995_13_gram156_right : Option (Grid 12) := box21995_13_gram156_rightRows.map Grid.ofRows
private theorem box21995_13_gram156_right_eq : splitChild? row21995Orientation.signs box21995_13_gram155_left 0 0 0 5 (182108026146858) true = box21995_13_gram156_right := by decide +kernel

private def box21995_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram156_left.bind (run row21995Orientation.signs 14 0x70527532738575327132703271203210738580537032325021505310))).map Grid.toRows)
private def box21995_13_gram157_run0 : Option (Grid 12) := box21995_13_gram157_run0Rows.map Grid.ofRows
private theorem box21995_13_gram157_run0_eq : (box21995_13_gram156_left.bind (run row21995Orientation.signs 14 0x70527532738575327132703271203210738580537032325021505310)) = box21995_13_gram157_run0 := by decide +kernel

private theorem box21995_13_gram157_run : box21995_13_gram156_left.bind (run row21995Orientation.signs 14 0x70527532738575327132703271203210738580537032325021505310) = box21995_13_gram157_run0 :=
  box21995_13_gram157_run0_eq

private def box21995_13_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram157_run0 0 0 1 11 (96063457379687) false).map Grid.toRows)
private def box21995_13_gram157_left : Option (Grid 12) := box21995_13_gram157_leftRows.map Grid.ofRows
private theorem box21995_13_gram157_left_eq : splitChild? row21995Orientation.signs box21995_13_gram157_run0 0 0 1 11 (96063457379687) false = box21995_13_gram157_left := by decide +kernel

private def box21995_13_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram157_run0 0 0 1 11 (96063457379687) true).map Grid.toRows)
private def box21995_13_gram157_right : Option (Grid 12) := box21995_13_gram157_rightRows.map Grid.ofRows
private theorem box21995_13_gram157_right_eq : splitChild? row21995Orientation.signs box21995_13_gram157_run0 0 0 1 11 (96063457379687) true = box21995_13_gram157_right := by decide +kernel

private def box21995_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram157_left.bind (run row21995Orientation.signs 32 0xa287a0877385a1647532a132a8b17051a6b0a3b071baa3b8a287a0877385a164b7327532a8b1a2b1a0b1a6b0a1b8a0877385a164a8327532a2b1a0b1a6b0a3b0a1b0a0877385a164a2b3a8327532a0b1a6b0a3b0a3b8a0877385a164a8327532a6b0a3b0a08773857532a0b1a891a164a2b3a6b0a0b1a16461b2a6b0a1b091b0b690a3b8a08773859083a8b285b18130a18798b382b380b38253b310a8b2a0b2b251b051))).map Grid.toRows)
private def box21995_13_gram158_run0 : Option (Grid 12) := box21995_13_gram158_run0Rows.map Grid.ofRows
private theorem box21995_13_gram158_run0_eq : (box21995_13_gram157_left.bind (run row21995Orientation.signs 32 0xa287a0877385a1647532a132a8b17051a6b0a3b071baa3b8a287a0877385a164b7327532a8b1a2b1a0b1a6b0a1b8a0877385a164a8327532a2b1a0b1a6b0a3b0a1b0a0877385a164a2b3a8327532a0b1a6b0a3b0a3b8a0877385a164a8327532a6b0a3b0a08773857532a0b1a891a164a2b3a6b0a0b1a16461b2a6b0a1b091b0b690a3b8a08773859083a8b285b18130a18798b382b380b38253b310a8b2a0b2b251b051)) = box21995_13_gram158_run0 := by decide +kernel

private def box21995_13_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram158_run0.bind (run row21995Orientation.signs 32 0xa287a0877385a1647532a132a8b17051a6b0a3b071baa3b8a287a0877385a164b7327532a8b1a2b1a0b1a6b0a1b8a0877385a164a8327532a2b1a0b1a6b0a3b0a1b0a0877385a164a2b3a8327532a0b1a6b0a3b0a3b8a0877385a164a8327532a6b0a3b0))).map Grid.toRows)
private def box21995_13_gram158_run32 : Option (Grid 12) := box21995_13_gram158_run32Rows.map Grid.ofRows
private theorem box21995_13_gram158_run32_eq : (box21995_13_gram158_run0.bind (run row21995Orientation.signs 32 0xa287a0877385a1647532a132a8b17051a6b0a3b071baa3b8a287a0877385a164b7327532a8b1a2b1a0b1a6b0a1b8a0877385a164a8327532a2b1a0b1a6b0a3b0a1b0a0877385a164a2b3a8327532a0b1a6b0a3b0a3b8a0877385a164a8327532a6b0a3b0)) = box21995_13_gram158_run32 := by decide +kernel

private def box21995_13_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram158_run32.bind (run row21995Orientation.signs 18 0xa287a0877385a1647532a132a8b17051a6b0a3b071baa3b8a287a0877385a164b7327532))).map Grid.toRows)
private def box21995_13_gram158_run64 : Option (Grid 12) := box21995_13_gram158_run64Rows.map Grid.ofRows
private theorem box21995_13_gram158_run64_eq : (box21995_13_gram158_run32.bind (run row21995Orientation.signs 18 0xa287a0877385a1647532a132a8b17051a6b0a3b071baa3b8a287a0877385a164b7327532)) = box21995_13_gram158_run64 := by decide +kernel

private theorem box21995_13_gram158_run : box21995_13_gram157_left.bind (run row21995Orientation.signs 82 0xa287a0877385a1647532a132a8b17051a6b0a3b071baa3b8a287a0877385a164b7327532a8b1a2b1a0b1a6b0a1b8a0877385a164a8327532a2b1a0b1a6b0a3b0a1b0a0877385a164a2b3a8327532a0b1a6b0a3b0a3b8a0877385a164a8327532a6b0a3b0a08773857532a0b1a891a164a2b3a6b0a0b1a16461b2a6b0a1b091b0b690a3b8a08773859083a8b285b18130a18798b382b380b38253b310a8b2a0b2b251b051) = box21995_13_gram158_run64 :=
  run_from_eq row21995Orientation.signs 32 50 0xa287a0877385a1647532a132a8b17051a6b0a3b071baa3b8a287a0877385a164b7327532a8b1a2b1a0b1a6b0a1b8a0877385a164a8327532a2b1a0b1a6b0a3b0a1b0a0877385a164a2b3a8327532a0b1a6b0a3b0a3b8a0877385a164a8327532a6b0a3b0a08773857532a0b1a891a164a2b3a6b0a0b1a16461b2a6b0a1b091b0b690a3b8a08773859083a8b285b18130a18798b382b380b38253b310a8b2a0b2b251b051 box21995_13_gram158_run0_eq (run_from_eq row21995Orientation.signs 32 18 0xa287a0877385a1647532a132a8b17051a6b0a3b071baa3b8a287a0877385a164b7327532a8b1a2b1a0b1a6b0a1b8a0877385a164a8327532a2b1a0b1a6b0a3b0a1b0a0877385a164a2b3a8327532a0b1a6b0a3b0a3b8a0877385a164a8327532a6b0a3b0 box21995_13_gram158_run32_eq (box21995_13_gram158_run64_eq))

private def box21995_13_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram158_run64 0 0 0 5 (179422830177986) false).map Grid.toRows)
private def box21995_13_gram158_left : Option (Grid 12) := box21995_13_gram158_leftRows.map Grid.ofRows
private theorem box21995_13_gram158_left_eq : splitChild? row21995Orientation.signs box21995_13_gram158_run64 0 0 0 5 (179422830177986) false = box21995_13_gram158_left := by decide +kernel

private def box21995_13_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram158_run64 0 0 0 5 (179422830177986) true).map Grid.toRows)
private def box21995_13_gram158_right : Option (Grid 12) := box21995_13_gram158_rightRows.map Grid.ofRows
private theorem box21995_13_gram158_right_eq : splitChild? row21995Orientation.signs box21995_13_gram158_run64 0 0 0 5 (179422830177986) true = box21995_13_gram158_right := by decide +kernel

private def box21995_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram158_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1a0b140b1b4a1b351b251b051a6b0b460325021505310))).map Grid.toRows)
private def box21995_13_gram159_run0 : Option (Grid 12) := box21995_13_gram159_run0Rows.map Grid.ofRows
private theorem box21995_13_gram159_run0_eq : (box21995_13_gram158_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1a0b140b1b4a1b351b251b051a6b0b460325021505310)) = box21995_13_gram159_run0 := by decide +kernel

private def box21995_13_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram159_run0.bind (run row21995Orientation.signs 5 0xa06460a2a072a642a2b1))).map Grid.toRows)
private def box21995_13_gram159_run32 : Option (Grid 12) := box21995_13_gram159_run32Rows.map Grid.ofRows
private theorem box21995_13_gram159_run32_eq : (box21995_13_gram159_run0.bind (run row21995Orientation.signs 5 0xa06460a2a072a642a2b1)) = box21995_13_gram159_run32 := by decide +kernel

private theorem box21995_13_gram159_run : box21995_13_gram158_left.bind (run row21995Orientation.signs 37 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1a0b140b1b4a1b351b251b051a6b0b460325021505310) = box21995_13_gram159_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1a0b140b1b4a1b351b251b051a6b0b460325021505310 box21995_13_gram159_run0_eq (box21995_13_gram159_run32_eq)

def box21995_13_gram159 : Tree 12 := .close 37 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1a0b140b1b4a1b351b251b051a6b0b460325021505310
private theorem box21995_13_gram159_checked : box21995_13_gram159.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram158_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram159_run (by decide +kernel)

private def box21995_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram158_right.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1a0b140b1b4a1b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram160_run0 : Option (Grid 12) := box21995_13_gram160_run0Rows.map Grid.ofRows
private theorem box21995_13_gram160_run0_eq : (box21995_13_gram158_right.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1a0b140b1b4a1b351b251b051325021505310)) = box21995_13_gram160_run0 := by decide +kernel

private def box21995_13_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram160_run0.bind (run row21995Orientation.signs 3 0xa06460a2a072))).map Grid.toRows)
private def box21995_13_gram160_run32 : Option (Grid 12) := box21995_13_gram160_run32Rows.map Grid.ofRows
private theorem box21995_13_gram160_run32_eq : (box21995_13_gram160_run0.bind (run row21995Orientation.signs 3 0xa06460a2a072)) = box21995_13_gram160_run32 := by decide +kernel

private theorem box21995_13_gram160_run : box21995_13_gram158_right.bind (run row21995Orientation.signs 35 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1a0b140b1b4a1b351b251b051325021505310) = box21995_13_gram160_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1a0b140b1b4a1b351b251b051325021505310 box21995_13_gram160_run0_eq (box21995_13_gram160_run32_eq)

def box21995_13_gram160 : Tree 12 := .close 35 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1a0b140b1b4a1b351b251b051325021505310
private theorem box21995_13_gram160_checked : box21995_13_gram160.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram158_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram160_run (by decide +kernel)

def box21995_13_gram158 : Tree 12 := .split 82 0xa287a0877385a1647532a132a8b17051a6b0a3b071baa3b8a287a0877385a164b7327532a8b1a2b1a0b1a6b0a1b8a0877385a164a8327532a2b1a0b1a6b0a3b0a1b0a0877385a164a2b3a8327532a0b1a6b0a3b0a3b8a0877385a164a8327532a6b0a3b0a08773857532a0b1a891a164a2b3a6b0a0b1a16461b2a6b0a1b091b0b690a3b8a08773859083a8b285b18130a18798b382b380b38253b310a8b2a0b2b251b051 0 5 (179422830177986) box21995_13_gram159 box21995_13_gram160
private theorem box21995_13_gram158_checked : box21995_13_gram158.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram157_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram158_run box21995_13_gram158_left_eq box21995_13_gram158_right_eq box21995_13_gram159_checked box21995_13_gram160_checked

private def box21995_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram157_right.bind (run row21995Orientation.signs 18 0x73857532b6907385753273859083753285b18130738598b382b380b385b1b310b251b051))).map Grid.toRows)
private def box21995_13_gram161_run0 : Option (Grid 12) := box21995_13_gram161_run0Rows.map Grid.ofRows
private theorem box21995_13_gram161_run0_eq : (box21995_13_gram157_right.bind (run row21995Orientation.signs 18 0x73857532b6907385753273859083753285b18130738598b382b380b385b1b310b251b051)) = box21995_13_gram161_run0 := by decide +kernel

private theorem box21995_13_gram161_run : box21995_13_gram157_right.bind (run row21995Orientation.signs 18 0x73857532b6907385753273859083753285b18130738598b382b380b385b1b310b251b051) = box21995_13_gram161_run0 :=
  box21995_13_gram161_run0_eq

private def box21995_13_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram161_run0 0 0 0 5 (179422830177986) false).map Grid.toRows)
private def box21995_13_gram161_left : Option (Grid 12) := box21995_13_gram161_leftRows.map Grid.ofRows
private theorem box21995_13_gram161_left_eq : splitChild? row21995Orientation.signs box21995_13_gram161_run0 0 0 0 5 (179422830177986) false = box21995_13_gram161_left := by decide +kernel

private def box21995_13_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram161_run0 0 0 0 5 (179422830177986) true).map Grid.toRows)
private def box21995_13_gram161_right : Option (Grid 12) := box21995_13_gram161_rightRows.map Grid.ofRows
private theorem box21995_13_gram161_right_eq : splitChild? row21995Orientation.signs box21995_13_gram161_run0 0 0 0 5 (179422830177986) true = box21995_13_gram161_right := by decide +kernel

private def box21995_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram161_left.bind (run row21995Orientation.signs 31 0xb3828271813071baa16482b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram162_run0 : Option (Grid 12) := box21995_13_gram162_run0Rows.map Grid.ofRows
private theorem box21995_13_gram162_run0_eq : (box21995_13_gram161_left.bind (run row21995Orientation.signs 31 0xb3828271813071baa16482b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310)) = box21995_13_gram162_run0 := by decide +kernel

private theorem box21995_13_gram162_run : box21995_13_gram161_left.bind (run row21995Orientation.signs 31 0xb3828271813071baa16482b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310) = box21995_13_gram162_run0 :=
  box21995_13_gram162_run0_eq

def box21995_13_gram162 : Tree 12 := .close 31 0xb3828271813071baa16482b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310
private theorem box21995_13_gram162_checked : box21995_13_gram162.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram161_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram162_run (by decide +kernel)

private def box21995_13_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram161_right.bind (run row21995Orientation.signs 30 0xa7b1b781b75171baa16461b2b7327532a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram163_run0 : Option (Grid 12) := box21995_13_gram163_run0Rows.map Grid.ofRows
private theorem box21995_13_gram163_run0_eq : (box21995_13_gram161_right.bind (run row21995Orientation.signs 30 0xa7b1b781b75171baa16461b2b7327532a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram163_run0 := by decide +kernel

private theorem box21995_13_gram163_run : box21995_13_gram161_right.bind (run row21995Orientation.signs 30 0xa7b1b781b75171baa16461b2b7327532a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram163_run0 :=
  box21995_13_gram163_run0_eq

def box21995_13_gram163 : Tree 12 := .close 30 0xa7b1b781b75171baa16461b2b7327532a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram163_checked : box21995_13_gram163.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram161_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram163_run (by decide +kernel)

def box21995_13_gram161 : Tree 12 := .split 18 0x73857532b6907385753273859083753285b18130738598b382b380b385b1b310b251b051 0 5 (179422830177986) box21995_13_gram162 box21995_13_gram163
private theorem box21995_13_gram161_checked : box21995_13_gram161.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram157_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram161_run box21995_13_gram161_left_eq box21995_13_gram161_right_eq box21995_13_gram162_checked box21995_13_gram163_checked

def box21995_13_gram157 : Tree 12 := .split 14 0x70527532738575327132703271203210738580537032325021505310 1 11 (96063457379687) box21995_13_gram158 box21995_13_gram161
private theorem box21995_13_gram157_checked : box21995_13_gram157.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram156_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram157_run box21995_13_gram157_left_eq box21995_13_gram157_right_eq box21995_13_gram158_checked box21995_13_gram161_checked

private def box21995_13_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram156_right.bind (run row21995Orientation.signs 12 0x705275327132703271203210738580537032325021505310))).map Grid.toRows)
private def box21995_13_gram164_run0 : Option (Grid 12) := box21995_13_gram164_run0Rows.map Grid.ofRows
private theorem box21995_13_gram164_run0_eq : (box21995_13_gram156_right.bind (run row21995Orientation.signs 12 0x705275327132703271203210738580537032325021505310)) = box21995_13_gram164_run0 := by decide +kernel

private theorem box21995_13_gram164_run : box21995_13_gram156_right.bind (run row21995Orientation.signs 12 0x705275327132703271203210738580537032325021505310) = box21995_13_gram164_run0 :=
  box21995_13_gram164_run0_eq

private def box21995_13_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram164_run0 0 0 1 11 (96063457379687) false).map Grid.toRows)
private def box21995_13_gram164_left : Option (Grid 12) := box21995_13_gram164_leftRows.map Grid.ofRows
private theorem box21995_13_gram164_left_eq : splitChild? row21995Orientation.signs box21995_13_gram164_run0 0 0 1 11 (96063457379687) false = box21995_13_gram164_left := by decide +kernel

private def box21995_13_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram164_run0 0 0 1 11 (96063457379687) true).map Grid.toRows)
private def box21995_13_gram164_right : Option (Grid 12) := box21995_13_gram164_rightRows.map Grid.ofRows
private theorem box21995_13_gram164_right_eq : splitChild? row21995Orientation.signs box21995_13_gram164_run0 0 0 1 11 (96063457379687) true = box21995_13_gram164_right := by decide +kernel

private def box21995_13_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram164_left.bind (run row21995Orientation.signs 32 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1a6b0a3b0a2877385a164a0727532a132a8b1a2b1a0b1a6b0a3b0a2877385a1647532a132a8b1a2b1a0b1a6b0a164a0b3a132a0b1a6b0a3b0a3b8a2877385a164a0b37532a8b1a0b1a6b0a3b8a1b8a187a0877385a164a8327532a0b1a6b0a3b0a0877385a164a832a0b1a6b0a3b0a1647532a0b1a6b07385a164a2b361b2a0b1a6b0a1b0b690a3b8a087a1649083a8b261b285b1a6b0b6908130a08798b382b380b39083a8b270527532b310a187738598b382b38253a8b2a0b2b351b251b051))).map Grid.toRows)
private def box21995_13_gram165_run0 : Option (Grid 12) := box21995_13_gram165_run0Rows.map Grid.ofRows
private theorem box21995_13_gram165_run0_eq : (box21995_13_gram164_left.bind (run row21995Orientation.signs 32 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1a6b0a3b0a2877385a164a0727532a132a8b1a2b1a0b1a6b0a3b0a2877385a1647532a132a8b1a2b1a0b1a6b0a164a0b3a132a0b1a6b0a3b0a3b8a2877385a164a0b37532a8b1a0b1a6b0a3b8a1b8a187a0877385a164a8327532a0b1a6b0a3b0a0877385a164a832a0b1a6b0a3b0a1647532a0b1a6b07385a164a2b361b2a0b1a6b0a1b0b690a3b8a087a1649083a8b261b285b1a6b0b6908130a08798b382b380b39083a8b270527532b310a187738598b382b38253a8b2a0b2b351b251b051)) = box21995_13_gram165_run0 := by decide +kernel

private def box21995_13_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram165_run0.bind (run row21995Orientation.signs 32 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1a6b0a3b0a2877385a164a0727532a132a8b1a2b1a0b1a6b0a3b0a2877385a1647532a132a8b1a2b1a0b1a6b0a164a0b3a132a0b1a6b0a3b0a3b8a2877385a164a0b37532a8b1a0b1a6b0a3b8a1b8a187a0877385a164a8327532a0b1a6b0a3b0a0877385a164a832a0b1a6b0a3b0a1647532a0b1a6b07385a164a2b361b2a0b1))).map Grid.toRows)
private def box21995_13_gram165_run32 : Option (Grid 12) := box21995_13_gram165_run32Rows.map Grid.ofRows
private theorem box21995_13_gram165_run32_eq : (box21995_13_gram165_run0.bind (run row21995Orientation.signs 32 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1a6b0a3b0a2877385a164a0727532a132a8b1a2b1a0b1a6b0a3b0a2877385a1647532a132a8b1a2b1a0b1a6b0a164a0b3a132a0b1a6b0a3b0a3b8a2877385a164a0b37532a8b1a0b1a6b0a3b8a1b8a187a0877385a164a8327532a0b1a6b0a3b0a0877385a164a832a0b1a6b0a3b0a1647532a0b1a6b07385a164a2b361b2a0b1)) = box21995_13_gram165_run32 := by decide +kernel

private def box21995_13_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram165_run32.bind (run row21995Orientation.signs 32 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1a6b0a3b0a2877385a164a0727532a132a8b1a2b1a0b1a6b0a3b0a2877385a1647532a132a8b1a2b1a0b1a6b0a164a0b3a132a0b1a6b0a3b0a3b8a2877385a164))).map Grid.toRows)
private def box21995_13_gram165_run64 : Option (Grid 12) := box21995_13_gram165_run64Rows.map Grid.ofRows
private theorem box21995_13_gram165_run64_eq : (box21995_13_gram165_run32.bind (run row21995Orientation.signs 32 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1a6b0a3b0a2877385a164a0727532a132a8b1a2b1a0b1a6b0a3b0a2877385a1647532a132a8b1a2b1a0b1a6b0a164a0b3a132a0b1a6b0a3b0a3b8a2877385a164)) = box21995_13_gram165_run64 := by decide +kernel

private def box21995_13_gram165_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram165_run64.bind (run row21995Orientation.signs 11 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1))).map Grid.toRows)
private def box21995_13_gram165_run96 : Option (Grid 12) := box21995_13_gram165_run96Rows.map Grid.ofRows
private theorem box21995_13_gram165_run96_eq : (box21995_13_gram165_run64.bind (run row21995Orientation.signs 11 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1)) = box21995_13_gram165_run96 := by decide +kernel

private theorem box21995_13_gram165_run : box21995_13_gram164_left.bind (run row21995Orientation.signs 107 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1a6b0a3b0a2877385a164a0727532a132a8b1a2b1a0b1a6b0a3b0a2877385a1647532a132a8b1a2b1a0b1a6b0a164a0b3a132a0b1a6b0a3b0a3b8a2877385a164a0b37532a8b1a0b1a6b0a3b8a1b8a187a0877385a164a8327532a0b1a6b0a3b0a0877385a164a832a0b1a6b0a3b0a1647532a0b1a6b07385a164a2b361b2a0b1a6b0a1b0b690a3b8a087a1649083a8b261b285b1a6b0b6908130a08798b382b380b39083a8b270527532b310a187738598b382b38253a8b2a0b2b351b251b051) = box21995_13_gram165_run96 :=
  run_from_eq row21995Orientation.signs 32 75 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1a6b0a3b0a2877385a164a0727532a132a8b1a2b1a0b1a6b0a3b0a2877385a1647532a132a8b1a2b1a0b1a6b0a164a0b3a132a0b1a6b0a3b0a3b8a2877385a164a0b37532a8b1a0b1a6b0a3b8a1b8a187a0877385a164a8327532a0b1a6b0a3b0a0877385a164a832a0b1a6b0a3b0a1647532a0b1a6b07385a164a2b361b2a0b1a6b0a1b0b690a3b8a087a1649083a8b261b285b1a6b0b6908130a08798b382b380b39083a8b270527532b310a187738598b382b38253a8b2a0b2b351b251b051 box21995_13_gram165_run0_eq (run_from_eq row21995Orientation.signs 32 43 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1a6b0a3b0a2877385a164a0727532a132a8b1a2b1a0b1a6b0a3b0a2877385a1647532a132a8b1a2b1a0b1a6b0a164a0b3a132a0b1a6b0a3b0a3b8a2877385a164a0b37532a8b1a0b1a6b0a3b8a1b8a187a0877385a164a8327532a0b1a6b0a3b0a0877385a164a832a0b1a6b0a3b0a1647532a0b1a6b07385a164a2b361b2a0b1 box21995_13_gram165_run32_eq (run_from_eq row21995Orientation.signs 32 11 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1a6b0a3b0a2877385a164a0727532a132a8b1a2b1a0b1a6b0a3b0a2877385a1647532a132a8b1a2b1a0b1a6b0a164a0b3a132a0b1a6b0a3b0a3b8a2877385a164 box21995_13_gram165_run64_eq (box21995_13_gram165_run96_eq)))

private def box21995_13_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram165_run96 0 0 0 5 (184793222115729) false).map Grid.toRows)
private def box21995_13_gram165_left : Option (Grid 12) := box21995_13_gram165_leftRows.map Grid.ofRows
private theorem box21995_13_gram165_left_eq : splitChild? row21995Orientation.signs box21995_13_gram165_run96 0 0 0 5 (184793222115729) false = box21995_13_gram165_left := by decide +kernel

private def box21995_13_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram165_run96 0 0 0 5 (184793222115729) true).map Grid.toRows)
private def box21995_13_gram165_right : Option (Grid 12) := box21995_13_gram165_rightRows.map Grid.ofRows
private theorem box21995_13_gram165_right_eq : splitChild? row21995Orientation.signs box21995_13_gram165_run96 0 0 0 5 (184793222115729) true = box21995_13_gram165_right := by decide +kernel

private def box21995_13_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram165_left.bind (run row21995Orientation.signs 21 0xa532a5b1a2b1a271a1b07120321071baa16461b2a072b732a2b1b781b351b251b051a6b0325021505310))).map Grid.toRows)
private def box21995_13_gram166_run0 : Option (Grid 12) := box21995_13_gram166_run0Rows.map Grid.ofRows
private theorem box21995_13_gram166_run0_eq : (box21995_13_gram165_left.bind (run row21995Orientation.signs 21 0xa532a5b1a2b1a271a1b07120321071baa16461b2a072b732a2b1b781b351b251b051a6b0325021505310)) = box21995_13_gram166_run0 := by decide +kernel

private theorem box21995_13_gram166_run : box21995_13_gram165_left.bind (run row21995Orientation.signs 21 0xa532a5b1a2b1a271a1b07120321071baa16461b2a072b732a2b1b781b351b251b051a6b0325021505310) = box21995_13_gram166_run0 :=
  box21995_13_gram166_run0_eq

def box21995_13_gram166 : Tree 12 := .close 21 0xa532a5b1a2b1a271a1b07120321071baa16461b2a072b732a2b1b781b351b251b051a6b0325021505310
private theorem box21995_13_gram166_checked : box21995_13_gram166.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram165_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram166_run (by decide +kernel)

private def box21995_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram165_right.bind (run row21995Orientation.signs 23 0xa532a5b1a2b1a271a3b0a1b07120321071baa3b8a16461b2a072b732a2b1b781b351b251b051a6b0325021505310))).map Grid.toRows)
private def box21995_13_gram167_run0 : Option (Grid 12) := box21995_13_gram167_run0Rows.map Grid.ofRows
private theorem box21995_13_gram167_run0_eq : (box21995_13_gram165_right.bind (run row21995Orientation.signs 23 0xa532a5b1a2b1a271a3b0a1b07120321071baa3b8a16461b2a072b732a2b1b781b351b251b051a6b0325021505310)) = box21995_13_gram167_run0 := by decide +kernel

private theorem box21995_13_gram167_run : box21995_13_gram165_right.bind (run row21995Orientation.signs 23 0xa532a5b1a2b1a271a3b0a1b07120321071baa3b8a16461b2a072b732a2b1b781b351b251b051a6b0325021505310) = box21995_13_gram167_run0 :=
  box21995_13_gram167_run0_eq

def box21995_13_gram167 : Tree 12 := .close 23 0xa532a5b1a2b1a271a3b0a1b07120321071baa3b8a16461b2a072b732a2b1b781b351b251b051a6b0325021505310
private theorem box21995_13_gram167_checked : box21995_13_gram167.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram165_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram167_run (by decide +kernel)

def box21995_13_gram165 : Tree 12 := .split 107 0x71baa2877385a164a072b7327532a132a8b1a2b1a0b1a6b0a3b0a2877385a164a0727532a132a8b1a2b1a0b1a6b0a3b0a2877385a1647532a132a8b1a2b1a0b1a6b0a164a0b3a132a0b1a6b0a3b0a3b8a2877385a164a0b37532a8b1a0b1a6b0a3b8a1b8a187a0877385a164a8327532a0b1a6b0a3b0a0877385a164a832a0b1a6b0a3b0a1647532a0b1a6b07385a164a2b361b2a0b1a6b0a1b0b690a3b8a087a1649083a8b261b285b1a6b0b6908130a08798b382b380b39083a8b270527532b310a187738598b382b38253a8b2a0b2b351b251b051 0 5 (184793222115729) box21995_13_gram166 box21995_13_gram167
private theorem box21995_13_gram165_checked : box21995_13_gram165.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram164_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram165_run box21995_13_gram165_left_eq box21995_13_gram165_right_eq box21995_13_gram166_checked box21995_13_gram167_checked

private def box21995_13_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram164_right.bind (run row21995Orientation.signs 32 0xa287a8b1a0b1a1b8a164a893a6b0a3b0a3b8a087a832a2b1a0b1a3b0a164a2b3a0b1a6b0a1b0a3b8a087a164a832a6b0a3b0a0b1a164a6b0a0b1a164a2b361b270527532a6b0a1b0b690a3b8a08773859083a8b2a18798b382b380b3a8b2b3108253a0b285b1b251b051))).map Grid.toRows)
private def box21995_13_gram168_run0 : Option (Grid 12) := box21995_13_gram168_run0Rows.map Grid.ofRows
private theorem box21995_13_gram168_run0_eq : (box21995_13_gram164_right.bind (run row21995Orientation.signs 32 0xa287a8b1a0b1a1b8a164a893a6b0a3b0a3b8a087a832a2b1a0b1a3b0a164a2b3a0b1a6b0a1b0a3b8a087a164a832a6b0a3b0a0b1a164a6b0a0b1a164a2b361b270527532a6b0a1b0b690a3b8a08773859083a8b2a18798b382b380b3a8b2b3108253a0b285b1b251b051)) = box21995_13_gram168_run0 := by decide +kernel

private def box21995_13_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram168_run0.bind (run row21995Orientation.signs 21 0xa287a8b1a0b1a1b8a164a893a6b0a3b0a3b8a087a832a2b1a0b1a3b0a164a2b3a0b1a6b0a1b0a3b8a087))).map Grid.toRows)
private def box21995_13_gram168_run32 : Option (Grid 12) := box21995_13_gram168_run32Rows.map Grid.ofRows
private theorem box21995_13_gram168_run32_eq : (box21995_13_gram168_run0.bind (run row21995Orientation.signs 21 0xa287a8b1a0b1a1b8a164a893a6b0a3b0a3b8a087a832a2b1a0b1a3b0a164a2b3a0b1a6b0a1b0a3b8a087)) = box21995_13_gram168_run32 := by decide +kernel

private theorem box21995_13_gram168_run : box21995_13_gram164_right.bind (run row21995Orientation.signs 53 0xa287a8b1a0b1a1b8a164a893a6b0a3b0a3b8a087a832a2b1a0b1a3b0a164a2b3a0b1a6b0a1b0a3b8a087a164a832a6b0a3b0a0b1a164a6b0a0b1a164a2b361b270527532a6b0a1b0b690a3b8a08773859083a8b2a18798b382b380b3a8b2b3108253a0b285b1b251b051) = box21995_13_gram168_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0xa287a8b1a0b1a1b8a164a893a6b0a3b0a3b8a087a832a2b1a0b1a3b0a164a2b3a0b1a6b0a1b0a3b8a087a164a832a6b0a3b0a0b1a164a6b0a0b1a164a2b361b270527532a6b0a1b0b690a3b8a08773859083a8b2a18798b382b380b3a8b2b3108253a0b285b1b251b051 box21995_13_gram168_run0_eq (box21995_13_gram168_run32_eq)

private def box21995_13_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram168_run32 0 0 0 5 (184793222115729) false).map Grid.toRows)
private def box21995_13_gram168_left : Option (Grid 12) := box21995_13_gram168_leftRows.map Grid.ofRows
private theorem box21995_13_gram168_left_eq : splitChild? row21995Orientation.signs box21995_13_gram168_run32 0 0 0 5 (184793222115729) false = box21995_13_gram168_left := by decide +kernel

private def box21995_13_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram168_run32 0 0 0 5 (184793222115729) true).map Grid.toRows)
private def box21995_13_gram168_right : Option (Grid 12) := box21995_13_gram168_rightRows.map Grid.ofRows
private theorem box21995_13_gram168_right_eq : splitChild? row21995Orientation.signs box21995_13_gram168_run32 0 0 0 5 (184793222115729) true = box21995_13_gram168_right := by decide +kernel

private def box21995_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram168_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b140b1b351b251b051a6b0a3b0b4a0b460325021505310))).map Grid.toRows)
private def box21995_13_gram169_run0 : Option (Grid 12) := box21995_13_gram169_run0Rows.map Grid.ofRows
private theorem box21995_13_gram169_run0_eq : (box21995_13_gram168_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b140b1b351b251b051a6b0a3b0b4a0b460325021505310)) = box21995_13_gram169_run0 := by decide +kernel

private def box21995_13_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram169_run0.bind (run row21995Orientation.signs 5 0xa06460a2a072a642a2b1))).map Grid.toRows)
private def box21995_13_gram169_run32 : Option (Grid 12) := box21995_13_gram169_run32Rows.map Grid.ofRows
private theorem box21995_13_gram169_run32_eq : (box21995_13_gram169_run0.bind (run row21995Orientation.signs 5 0xa06460a2a072a642a2b1)) = box21995_13_gram169_run32 := by decide +kernel

private theorem box21995_13_gram169_run : box21995_13_gram168_left.bind (run row21995Orientation.signs 37 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b140b1b351b251b051a6b0a3b0b4a0b460325021505310) = box21995_13_gram169_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b140b1b351b251b051a6b0a3b0b4a0b460325021505310 box21995_13_gram169_run0_eq (box21995_13_gram169_run32_eq)

def box21995_13_gram169 : Tree 12 := .close 37 0xa06460a2a072a642a2b142b1a0b140b1a271b461a6b0a1b0b4a0b690712071ba61a4a1649083805361b260b2a072b732a132a2b140b1b351b251b051a6b0a3b0b4a0b460325021505310
private theorem box21995_13_gram169_checked : box21995_13_gram169.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram168_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram169_run (by decide +kernel)

private def box21995_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram168_right.bind (run row21995Orientation.signs 31 0xa06460a2a072a642a2b142b1a0b140b1b4a1a271b461a6b0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1b251b051a6b0325021505310))).map Grid.toRows)
private def box21995_13_gram170_run0 : Option (Grid 12) := box21995_13_gram170_run0Rows.map Grid.ofRows
private theorem box21995_13_gram170_run0_eq : (box21995_13_gram168_right.bind (run row21995Orientation.signs 31 0xa06460a2a072a642a2b142b1a0b140b1b4a1a271b461a6b0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1b251b051a6b0325021505310)) = box21995_13_gram170_run0 := by decide +kernel

private theorem box21995_13_gram170_run : box21995_13_gram168_right.bind (run row21995Orientation.signs 31 0xa06460a2a072a642a2b142b1a0b140b1b4a1a271b461a6b0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1b251b051a6b0325021505310) = box21995_13_gram170_run0 :=
  box21995_13_gram170_run0_eq

def box21995_13_gram170 : Tree 12 := .close 31 0xa06460a2a072a642a2b142b1a0b140b1b4a1a271b461a6b0b690712071ba61a4a1649083805361b260b2a072b732a132a2b1b251b051a6b0325021505310
private theorem box21995_13_gram170_checked : box21995_13_gram170.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram168_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram170_run (by decide +kernel)

def box21995_13_gram168 : Tree 12 := .split 53 0xa287a8b1a0b1a1b8a164a893a6b0a3b0a3b8a087a832a2b1a0b1a3b0a164a2b3a0b1a6b0a1b0a3b8a087a164a832a6b0a3b0a0b1a164a6b0a0b1a164a2b361b270527532a6b0a1b0b690a3b8a08773859083a8b2a18798b382b380b3a8b2b3108253a0b285b1b251b051 0 5 (184793222115729) box21995_13_gram169 box21995_13_gram170
private theorem box21995_13_gram168_checked : box21995_13_gram168.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram164_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram168_run box21995_13_gram168_left_eq box21995_13_gram168_right_eq box21995_13_gram169_checked box21995_13_gram170_checked

def box21995_13_gram164 : Tree 12 := .split 12 0x705275327132703271203210738580537032325021505310 1 11 (96063457379687) box21995_13_gram165 box21995_13_gram168
private theorem box21995_13_gram164_checked : box21995_13_gram164.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram156_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram164_run box21995_13_gram164_left_eq box21995_13_gram164_right_eq box21995_13_gram165_checked box21995_13_gram168_checked

def box21995_13_gram156 : Tree 12 := .split 0 0x0 0 5 (182108026146858) box21995_13_gram157 box21995_13_gram164
theorem box21995_13_gram156_checked : box21995_13_gram156.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram155_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram156_run box21995_13_gram156_left_eq box21995_13_gram156_right_eq box21995_13_gram157_checked box21995_13_gram164_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
