module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram135_right.bind (run row21995Orientation.signs 3 0x908380535310))).map Grid.toRows)
private def box21995_9_gram147_run0 : Option (Grid 12) := box21995_9_gram147_run0Rows.map Grid.ofRows
private theorem box21995_9_gram147_run0_eq : (box21995_9_gram135_right.bind (run row21995Orientation.signs 3 0x908380535310)) = box21995_9_gram147_run0 := by decide +kernel

private theorem box21995_9_gram147_run : box21995_9_gram135_right.bind (run row21995Orientation.signs 3 0x908380535310) = box21995_9_gram147_run0 :=
  box21995_9_gram147_run0_eq

private def box21995_9_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram147_run0 0 0 1 11 (109150172965075) false).map Grid.toRows)
private def box21995_9_gram147_left : Option (Grid 12) := box21995_9_gram147_leftRows.map Grid.ofRows
private theorem box21995_9_gram147_left_eq : splitChild? row21995Orientation.signs box21995_9_gram147_run0 0 0 1 11 (109150172965075) false = box21995_9_gram147_left := by decide +kernel

private def box21995_9_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram147_run0 0 0 1 11 (109150172965075) true).map Grid.toRows)
private def box21995_9_gram147_right : Option (Grid 12) := box21995_9_gram147_rightRows.map Grid.ofRows
private theorem box21995_9_gram147_right_eq : splitChild? row21995Orientation.signs box21995_9_gram147_run0 0 0 1 11 (109150172965075) true = box21995_9_gram147_right := by decide +kernel

private def box21995_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram147_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_9_gram148_run0 : Option (Grid 12) := box21995_9_gram148_run0Rows.map Grid.ofRows
private theorem box21995_9_gram148_run0_eq : (box21995_9_gram147_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_9_gram148_run0 := by decide +kernel

private theorem box21995_9_gram148_run : box21995_9_gram147_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_9_gram148_run0 :=
  box21995_9_gram148_run0_eq

private def box21995_9_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram148_run0 0 0 0 5 (202109003272358) false).map Grid.toRows)
private def box21995_9_gram148_left : Option (Grid 12) := box21995_9_gram148_leftRows.map Grid.ofRows
private theorem box21995_9_gram148_left_eq : splitChild? row21995Orientation.signs box21995_9_gram148_run0 0 0 0 5 (202109003272358) false = box21995_9_gram148_left := by decide +kernel

private def box21995_9_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram148_run0 0 0 0 5 (202109003272358) true).map Grid.toRows)
private def box21995_9_gram148_right : Option (Grid 12) := box21995_9_gram148_rightRows.map Grid.ofRows
private theorem box21995_9_gram148_right_eq : splitChild? row21995Orientation.signs box21995_9_gram148_run0 0 0 0 5 (202109003272358) true = box21995_9_gram148_right := by decide +kernel

private def box21995_9_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram148_left.bind (run row21995Orientation.signs 17 0x40b1b460a3b8b6907120321090838053a8b260b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram149_run0 : Option (Grid 12) := box21995_9_gram149_run0Rows.map Grid.ofRows
private theorem box21995_9_gram149_run0_eq : (box21995_9_gram148_left.bind (run row21995Orientation.signs 17 0x40b1b460a3b8b6907120321090838053a8b260b27032b351b251b051325021505310)) = box21995_9_gram149_run0 := by decide +kernel

private theorem box21995_9_gram149_run : box21995_9_gram148_left.bind (run row21995Orientation.signs 17 0x40b1b460a3b8b6907120321090838053a8b260b27032b351b251b051325021505310) = box21995_9_gram149_run0 :=
  box21995_9_gram149_run0_eq

private def box21995_9_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram149_run0 0 0 1 11 (106289080761636) false).map Grid.toRows)
private def box21995_9_gram149_left : Option (Grid 12) := box21995_9_gram149_leftRows.map Grid.ofRows
private theorem box21995_9_gram149_left_eq : splitChild? row21995Orientation.signs box21995_9_gram149_run0 0 0 1 11 (106289080761636) false = box21995_9_gram149_left := by decide +kernel

private def box21995_9_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram149_run0 0 0 1 11 (106289080761636) true).map Grid.toRows)
private def box21995_9_gram149_right : Option (Grid 12) := box21995_9_gram149_rightRows.map Grid.ofRows
private theorem box21995_9_gram149_right_eq : splitChild? row21995Orientation.signs box21995_9_gram149_run0 0 0 1 11 (106289080761636) true = box21995_9_gram149_right := by decide +kernel

private def box21995_9_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram149_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a1b071baa1b5a194a094a164a5b3a2b3a0b3b7627652b732a091a6b091b061b0b6909460a3b87385a16485b3a0b39083a8b265b261b260b240b1a6b0b690b460b310a3b898b382b3a0b3a8b2a0b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_9_gram150_run0 : Option (Grid 12) := box21995_9_gram150_run0Rows.map Grid.ofRows
private theorem box21995_9_gram150_run0_eq : (box21995_9_gram149_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a1b071baa1b5a194a094a164a5b3a2b3a0b3b7627652b732a091a6b091b061b0b6909460a3b87385a16485b3a0b39083a8b265b261b260b240b1a6b0b690b460b310a3b898b382b3a0b3a8b2a0b260b240b1b351b251b051b460)) = box21995_9_gram150_run0 := by decide +kernel

private def box21995_9_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram150_run0.bind (run row21995Orientation.signs 17 0xa072a2b1a0b1a271a1b071baa1b5a194a094a164a5b3a2b3a0b3b7627652b732a091))).map Grid.toRows)
private def box21995_9_gram150_run32 : Option (Grid 12) := box21995_9_gram150_run32Rows.map Grid.ofRows
private theorem box21995_9_gram150_run32_eq : (box21995_9_gram150_run0.bind (run row21995Orientation.signs 17 0xa072a2b1a0b1a271a1b071baa1b5a194a094a164a5b3a2b3a0b3b7627652b732a091)) = box21995_9_gram150_run32 := by decide +kernel

private theorem box21995_9_gram150_run : box21995_9_gram149_left.bind (run row21995Orientation.signs 49 0xa072a2b1a0b1a271a1b071baa1b5a194a094a164a5b3a2b3a0b3b7627652b732a091a6b091b061b0b6909460a3b87385a16485b3a0b39083a8b265b261b260b240b1a6b0b690b460b310a3b898b382b3a0b3a8b2a0b260b240b1b351b251b051b460) = box21995_9_gram150_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xa072a2b1a0b1a271a1b071baa1b5a194a094a164a5b3a2b3a0b3b7627652b732a091a6b091b061b0b6909460a3b87385a16485b3a0b39083a8b265b261b260b240b1a6b0b690b460b310a3b898b382b3a0b3a8b2a0b260b240b1b351b251b051b460 box21995_9_gram150_run0_eq (box21995_9_gram150_run32_eq)

def box21995_9_gram150 : Tree 12 := .close 49 0xa072a2b1a0b1a271a1b071baa1b5a194a094a164a5b3a2b3a0b3b7627652b732a091a6b091b061b0b6909460a3b87385a16485b3a0b39083a8b265b261b260b240b1a6b0b690b460b310a3b898b382b3a0b3a8b2a0b260b240b1b351b251b051b460
private theorem box21995_9_gram150_checked : box21995_9_gram150.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram149_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram150_run (by decide +kernel)

private def box21995_9_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram149_right.bind (run row21995Orientation.signs 32 0xb1a7a1877194a1649781b741a8b0b4a0a69074ba7194a094a0b39083b73274b140b1a091b460946074ba97b8a3b87385a16498b385b3a8b261b260b2b73240b1a6b091b0b690b460b720b310738585b382b3a0b380b3a0b260b240b1b351b251b051))).map Grid.toRows)
private def box21995_9_gram151_run0 : Option (Grid 12) := box21995_9_gram151_run0Rows.map Grid.ofRows
private theorem box21995_9_gram151_run0_eq : (box21995_9_gram149_right.bind (run row21995Orientation.signs 32 0xb1a7a1877194a1649781b741a8b0b4a0a69074ba7194a094a0b39083b73274b140b1a091b460946074ba97b8a3b87385a16498b385b3a8b261b260b2b73240b1a6b091b0b690b460b720b310738585b382b3a0b380b3a0b260b240b1b351b251b051)) = box21995_9_gram151_run0 := by decide +kernel

private def box21995_9_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram151_run0.bind (run row21995Orientation.signs 17 0xb1a7a1877194a1649781b741a8b0b4a0a69074ba7194a094a0b39083b73274b140b1))).map Grid.toRows)
private def box21995_9_gram151_run32 : Option (Grid 12) := box21995_9_gram151_run32Rows.map Grid.ofRows
private theorem box21995_9_gram151_run32_eq : (box21995_9_gram151_run0.bind (run row21995Orientation.signs 17 0xb1a7a1877194a1649781b741a8b0b4a0a69074ba7194a094a0b39083b73274b140b1)) = box21995_9_gram151_run32 := by decide +kernel

private theorem box21995_9_gram151_run : box21995_9_gram149_right.bind (run row21995Orientation.signs 49 0xb1a7a1877194a1649781b741a8b0b4a0a69074ba7194a094a0b39083b73274b140b1a091b460946074ba97b8a3b87385a16498b385b3a8b261b260b2b73240b1a6b091b0b690b460b720b310738585b382b3a0b380b3a0b260b240b1b351b251b051) = box21995_9_gram151_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb1a7a1877194a1649781b741a8b0b4a0a69074ba7194a094a0b39083b73274b140b1a091b460946074ba97b8a3b87385a16498b385b3a8b261b260b2b73240b1a6b091b0b690b460b720b310738585b382b3a0b380b3a0b260b240b1b351b251b051 box21995_9_gram151_run0_eq (box21995_9_gram151_run32_eq)

def box21995_9_gram151 : Tree 12 := .close 49 0xb1a7a1877194a1649781b741a8b0b4a0a69074ba7194a094a0b39083b73274b140b1a091b460946074ba97b8a3b87385a16498b385b3a8b261b260b2b73240b1a6b091b0b690b460b720b310738585b382b3a0b380b3a0b260b240b1b351b251b051
private theorem box21995_9_gram151_checked : box21995_9_gram151.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram149_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram151_run (by decide +kernel)

def box21995_9_gram149 : Tree 12 := .split 17 0x40b1b460a3b8b6907120321090838053a8b260b27032b351b251b051325021505310 1 11 (106289080761636) box21995_9_gram150 box21995_9_gram151
private theorem box21995_9_gram149_checked : box21995_9_gram149.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram148_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram149_run box21995_9_gram149_left_eq box21995_9_gram149_right_eq box21995_9_gram150_checked box21995_9_gram151_checked

private def box21995_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram148_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a164a893b732a3b0a690a094a0b1a09140919460b720a1b5a164a5b361b27132409191b0b690a6909460a3b8a2b3a0b39083a8b2a0b260b2a3b8738598b385b382b3b25381538053a8b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram152_run0 : Option (Grid 12) := box21995_9_gram152_run0Rows.map Grid.ofRows
private theorem box21995_9_gram152_run0_eq : (box21995_9_gram148_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a164a893b732a3b0a690a094a0b1a09140919460b720a1b5a164a5b361b27132409191b0b690a6909460a3b8a2b3a0b39083a8b2a0b260b2a3b8738598b385b382b3b25381538053a8b2b351b251b051325021505310)) = box21995_9_gram152_run0 := by decide +kernel

private def box21995_9_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram152_run0.bind (run row21995Orientation.signs 16 0xa271a23171baa3b8a1b8a164a893b732a3b0a690a094a0b1a09140919460b720))).map Grid.toRows)
private def box21995_9_gram152_run32 : Option (Grid 12) := box21995_9_gram152_run32Rows.map Grid.ofRows
private theorem box21995_9_gram152_run32_eq : (box21995_9_gram152_run0.bind (run row21995Orientation.signs 16 0xa271a23171baa3b8a1b8a164a893b732a3b0a690a094a0b1a09140919460b720)) = box21995_9_gram152_run32 := by decide +kernel

private theorem box21995_9_gram152_run : box21995_9_gram148_right.bind (run row21995Orientation.signs 48 0xa271a23171baa3b8a1b8a164a893b732a3b0a690a094a0b1a09140919460b720a1b5a164a5b361b27132409191b0b690a6909460a3b8a2b3a0b39083a8b2a0b260b2a3b8738598b385b382b3b25381538053a8b2b351b251b051325021505310) = box21995_9_gram152_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xa271a23171baa3b8a1b8a164a893b732a3b0a690a094a0b1a09140919460b720a1b5a164a5b361b27132409191b0b690a6909460a3b8a2b3a0b39083a8b2a0b260b2a3b8738598b385b382b3b25381538053a8b2b351b251b051325021505310 box21995_9_gram152_run0_eq (box21995_9_gram152_run32_eq)

def box21995_9_gram152 : Tree 12 := .close 48 0xa271a23171baa3b8a1b8a164a893b732a3b0a690a094a0b1a09140919460b720a1b5a164a5b361b27132409191b0b690a6909460a3b8a2b3a0b39083a8b2a0b260b2a3b8738598b385b382b3b25381538053a8b2b351b251b051325021505310
private theorem box21995_9_gram152_checked : box21995_9_gram152.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram148_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram152_run (by decide +kernel)

def box21995_9_gram148 : Tree 12 := .split 2 0xb690b051 0 5 (202109003272358) box21995_9_gram149 box21995_9_gram152
private theorem box21995_9_gram148_checked : box21995_9_gram148.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram147_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram148_run box21995_9_gram148_left_eq box21995_9_gram148_right_eq box21995_9_gram149_checked box21995_9_gram152_checked

private def box21995_9_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram147_right.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_9_gram153_run0 : Option (Grid 12) := box21995_9_gram153_run0Rows.map Grid.ofRows
private theorem box21995_9_gram153_run0_eq : (box21995_9_gram147_right.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_9_gram153_run0 := by decide +kernel

private theorem box21995_9_gram153_run : box21995_9_gram147_right.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_9_gram153_run0 :=
  box21995_9_gram153_run0_eq

private def box21995_9_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram153_run0 0 0 0 5 (202109003272358) false).map Grid.toRows)
private def box21995_9_gram153_left : Option (Grid 12) := box21995_9_gram153_leftRows.map Grid.ofRows
private theorem box21995_9_gram153_left_eq : splitChild? row21995Orientation.signs box21995_9_gram153_run0 0 0 0 5 (202109003272358) false = box21995_9_gram153_left := by decide +kernel

private def box21995_9_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram153_run0 0 0 0 5 (202109003272358) true).map Grid.toRows)
private def box21995_9_gram153_right : Option (Grid 12) := box21995_9_gram153_rightRows.map Grid.ofRows
private theorem box21995_9_gram153_right_eq : splitChild? row21995Orientation.signs box21995_9_gram153_run0 0 0 0 5 (202109003272358) true = box21995_9_gram153_right := by decide +kernel

private def box21995_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram153_left.bind (run row21995Orientation.signs 30 0x74bab7327532713240b1b4607385753240b1b690b46060b2b6907120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram154_run0 : Option (Grid 12) := box21995_9_gram154_run0Rows.map Grid.ofRows
private theorem box21995_9_gram154_run0_eq : (box21995_9_gram153_left.bind (run row21995Orientation.signs 30 0x74bab7327532713240b1b4607385753240b1b690b46060b2b6907120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310)) = box21995_9_gram154_run0 := by decide +kernel

private theorem box21995_9_gram154_run : box21995_9_gram153_left.bind (run row21995Orientation.signs 30 0x74bab7327532713240b1b4607385753240b1b690b46060b2b6907120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310) = box21995_9_gram154_run0 :=
  box21995_9_gram154_run0_eq

private def box21995_9_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram154_run0 0 0 1 11 (112011265168514) false).map Grid.toRows)
private def box21995_9_gram154_left : Option (Grid 12) := box21995_9_gram154_leftRows.map Grid.ofRows
private theorem box21995_9_gram154_left_eq : splitChild? row21995Orientation.signs box21995_9_gram154_run0 0 0 1 11 (112011265168514) false = box21995_9_gram154_left := by decide +kernel

private def box21995_9_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram154_run0 0 0 1 11 (112011265168514) true).map Grid.toRows)
private def box21995_9_gram154_right : Option (Grid 12) := box21995_9_gram154_rightRows.map Grid.ofRows
private theorem box21995_9_gram154_right_eq : splitChild? row21995Orientation.signs box21995_9_gram154_run0 0 0 1 11 (112011265168514) true = box21995_9_gram154_right := by decide +kernel

private def box21995_9_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram154_left.bind (run row21995Orientation.signs 32 0x974174ba97b87194b741b460946074ba719460b2b73240b1978191b0b690b4609460b720b31074ba7385719485b3815360b2b73285b140b174919781b351b251b05191b0b4609460))).map Grid.toRows)
private def box21995_9_gram155_run0 : Option (Grid 12) := box21995_9_gram155_run0Rows.map Grid.ofRows
private theorem box21995_9_gram155_run0_eq : (box21995_9_gram154_left.bind (run row21995Orientation.signs 32 0x974174ba97b87194b741b460946074ba719460b2b73240b1978191b0b690b4609460b720b31074ba7385719485b3815360b2b73285b140b174919781b351b251b05191b0b4609460)) = box21995_9_gram155_run0 := by decide +kernel

private def box21995_9_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram155_run0.bind (run row21995Orientation.signs 4 0x974174ba97b87194))).map Grid.toRows)
private def box21995_9_gram155_run32 : Option (Grid 12) := box21995_9_gram155_run32Rows.map Grid.ofRows
private theorem box21995_9_gram155_run32_eq : (box21995_9_gram155_run0.bind (run row21995Orientation.signs 4 0x974174ba97b87194)) = box21995_9_gram155_run32 := by decide +kernel

private theorem box21995_9_gram155_run : box21995_9_gram154_left.bind (run row21995Orientation.signs 36 0x974174ba97b87194b741b460946074ba719460b2b73240b1978191b0b690b4609460b720b31074ba7385719485b3815360b2b73285b140b174919781b351b251b05191b0b4609460) = box21995_9_gram155_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x974174ba97b87194b741b460946074ba719460b2b73240b1978191b0b690b4609460b720b31074ba7385719485b3815360b2b73285b140b174919781b351b251b05191b0b4609460 box21995_9_gram155_run0_eq (box21995_9_gram155_run32_eq)

def box21995_9_gram155 : Tree 12 := .close 36 0x974174ba97b87194b741b460946074ba719460b2b73240b1978191b0b690b4609460b720b31074ba7385719485b3815360b2b73285b140b174919781b351b251b05191b0b4609460
private theorem box21995_9_gram155_checked : box21995_9_gram155.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram154_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram155_run (by decide +kernel)

private def box21995_9_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram154_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a4a1947194a164749197819471b74161b0b690a69074ba97b8719498b3a0b38153a8b2b73291b0b4609460b720b31074baa3b8738585b382b3a8b2a0b260b2b73240b19781b351b251b05191b0))).map Grid.toRows)
private def box21995_9_gram156_run0 : Option (Grid 12) := box21995_9_gram156_run0Rows.map Grid.ofRows
private theorem box21995_9_gram156_run0_eq : (box21995_9_gram154_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a4a1947194a164749197819471b74161b0b690a69074ba97b8719498b3a0b38153a8b2b73291b0b4609460b720b31074baa3b8738585b382b3a8b2a0b260b2b73240b19781b351b251b05191b0)) = box21995_9_gram156_run0 := by decide +kernel

private def box21995_9_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram156_run0.bind (run row21995Orientation.signs 9 0xb1a7a187b7a4a1947194a164749197819471))).map Grid.toRows)
private def box21995_9_gram156_run32 : Option (Grid 12) := box21995_9_gram156_run32Rows.map Grid.ofRows
private theorem box21995_9_gram156_run32_eq : (box21995_9_gram156_run0.bind (run row21995Orientation.signs 9 0xb1a7a187b7a4a1947194a164749197819471)) = box21995_9_gram156_run32 := by decide +kernel

private theorem box21995_9_gram156_run : box21995_9_gram154_right.bind (run row21995Orientation.signs 41 0xb1a7a187b7a4a1947194a164749197819471b74161b0b690a69074ba97b8719498b3a0b38153a8b2b73291b0b4609460b720b31074baa3b8738585b382b3a8b2a0b260b2b73240b19781b351b251b05191b0) = box21995_9_gram156_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb1a7a187b7a4a1947194a164749197819471b74161b0b690a69074ba97b8719498b3a0b38153a8b2b73291b0b4609460b720b31074baa3b8738585b382b3a8b2a0b260b2b73240b19781b351b251b05191b0 box21995_9_gram156_run0_eq (box21995_9_gram156_run32_eq)

def box21995_9_gram156 : Tree 12 := .close 41 0xb1a7a187b7a4a1947194a164749197819471b74161b0b690a69074ba97b8719498b3a0b38153a8b2b73291b0b4609460b720b31074baa3b8738585b382b3a8b2a0b260b2b73240b19781b351b251b05191b0
private theorem box21995_9_gram156_checked : box21995_9_gram156.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram154_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram156_run (by decide +kernel)

def box21995_9_gram154 : Tree 12 := .split 30 0x74bab7327532713240b1b4607385753240b1b690b46060b2b6907120321097b8738598b385b39083805360b2b7327032b351b251b051325021505310 1 11 (112011265168514) box21995_9_gram155 box21995_9_gram156
private theorem box21995_9_gram154_checked : box21995_9_gram154.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram153_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram154_run box21995_9_gram154_left_eq box21995_9_gram154_right_eq box21995_9_gram155_checked box21995_9_gram156_checked

private def box21995_9_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram153_right.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a1647491b7819781a690946074baa1877194a094a0b3a891a09140919781b460946074ba71ba97b8a3b8a1b5a164a5b3a8b2409161b0b690a690b4609460b720a0b382538153a0b260b2b7327132409191b0b69094603210a3b8738598b385b39083b2538053a8b260b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram157_run0 : Option (Grid 12) := box21995_9_gram157_run0Rows.map Grid.ofRows
private theorem box21995_9_gram157_run0_eq : (box21995_9_gram153_right.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a1647491b7819781a690946074baa1877194a094a0b3a891a09140919781b460946074ba71ba97b8a3b8a1b5a164a5b3a8b2409161b0b690a690b4609460b720a0b382538153a0b260b2b7327132409191b0b69094603210a3b8738598b385b39083b2538053a8b260b2b351b251b051325021505310)) = box21995_9_gram157_run0 := by decide +kernel

private def box21995_9_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram157_run0.bind (run row21995Orientation.signs 30 0xb1a7a18771a4a1647491b7819781a690946074baa1877194a094a0b3a891a09140919781b460946074ba71ba97b8a3b8a1b5a164a5b3a8b2409161b0))).map Grid.toRows)
private def box21995_9_gram157_run32 : Option (Grid 12) := box21995_9_gram157_run32Rows.map Grid.ofRows
private theorem box21995_9_gram157_run32_eq : (box21995_9_gram157_run0.bind (run row21995Orientation.signs 30 0xb1a7a18771a4a1647491b7819781a690946074baa1877194a094a0b3a891a09140919781b460946074ba71ba97b8a3b8a1b5a164a5b3a8b2409161b0)) = box21995_9_gram157_run32 := by decide +kernel

private theorem box21995_9_gram157_run : box21995_9_gram153_right.bind (run row21995Orientation.signs 62 0xb1a7a18771a4a1647491b7819781a690946074baa1877194a094a0b3a891a09140919781b460946074ba71ba97b8a3b8a1b5a164a5b3a8b2409161b0b690a690b4609460b720a0b382538153a0b260b2b7327132409191b0b69094603210a3b8738598b385b39083b2538053a8b260b2b351b251b051325021505310) = box21995_9_gram157_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0xb1a7a18771a4a1647491b7819781a690946074baa1877194a094a0b3a891a09140919781b460946074ba71ba97b8a3b8a1b5a164a5b3a8b2409161b0b690a690b4609460b720a0b382538153a0b260b2b7327132409191b0b69094603210a3b8738598b385b39083b2538053a8b260b2b351b251b051325021505310 box21995_9_gram157_run0_eq (box21995_9_gram157_run32_eq)

def box21995_9_gram157 : Tree 12 := .close 62 0xb1a7a18771a4a1647491b7819781a690946074baa1877194a094a0b3a891a09140919781b460946074ba71ba97b8a3b8a1b5a164a5b3a8b2409161b0b690a690b4609460b720a0b382538153a0b260b2b7327132409191b0b69094603210a3b8738598b385b39083b2538053a8b260b2b351b251b051325021505310
private theorem box21995_9_gram157_checked : box21995_9_gram157.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram153_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram157_run (by decide +kernel)

def box21995_9_gram153 : Tree 12 := .split 2 0xb690b051 0 5 (202109003272358) box21995_9_gram154 box21995_9_gram157
private theorem box21995_9_gram153_checked : box21995_9_gram153.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram147_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram153_run box21995_9_gram153_left_eq box21995_9_gram153_right_eq box21995_9_gram154_checked box21995_9_gram157_checked

def box21995_9_gram147 : Tree 12 := .split 3 0x908380535310 1 11 (109150172965075) box21995_9_gram148 box21995_9_gram153
theorem box21995_9_gram147_checked : box21995_9_gram147.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram135_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram147_run box21995_9_gram147_left_eq box21995_9_gram147_right_eq box21995_9_gram148_checked box21995_9_gram153_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
