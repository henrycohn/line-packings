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
private def box21995_13_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram276_left.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_13_gram277_run0 : Option (Grid 12) := box21995_13_gram277_run0Rows.map Grid.ofRows
private theorem box21995_13_gram277_run0_eq : (box21995_13_gram276_left.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_13_gram277_run0 := by decide +kernel

private theorem box21995_13_gram277_run : box21995_13_gram276_left.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_13_gram277_run0 :=
  box21995_13_gram277_run0_eq

private def box21995_13_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram277_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box21995_13_gram277_left : Option (Grid 12) := box21995_13_gram277_leftRows.map Grid.ofRows
private theorem box21995_13_gram277_left_eq : splitChild? row21995Orientation.signs box21995_13_gram277_run0 0 0 0 5 (192848810022344) false = box21995_13_gram277_left := by decide +kernel

private def box21995_13_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram277_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box21995_13_gram277_right : Option (Grid 12) := box21995_13_gram277_rightRows.map Grid.ofRows
private theorem box21995_13_gram277_right_eq : splitChild? row21995Orientation.signs box21995_13_gram277_run0 0 0 0 5 (192848810022344) true = box21995_13_gram277_right := by decide +kernel

private def box21995_13_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram277_left.bind (run row21995Orientation.signs 8 0x75327032321073859083805321505310))).map Grid.toRows)
private def box21995_13_gram278_run0 : Option (Grid 12) := box21995_13_gram278_run0Rows.map Grid.ofRows
private theorem box21995_13_gram278_run0_eq : (box21995_13_gram277_left.bind (run row21995Orientation.signs 8 0x75327032321073859083805321505310)) = box21995_13_gram278_run0 := by decide +kernel

private theorem box21995_13_gram278_run : box21995_13_gram277_left.bind (run row21995Orientation.signs 8 0x75327032321073859083805321505310) = box21995_13_gram278_run0 :=
  box21995_13_gram278_run0_eq

private def box21995_13_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram278_run0 0 0 1 11 (107004443824065) false).map Grid.toRows)
private def box21995_13_gram278_left : Option (Grid 12) := box21995_13_gram278_leftRows.map Grid.ofRows
private theorem box21995_13_gram278_left_eq : splitChild? row21995Orientation.signs box21995_13_gram278_run0 0 0 1 11 (107004443824065) false = box21995_13_gram278_left := by decide +kernel

private def box21995_13_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram278_run0 0 0 1 11 (107004443824065) true).map Grid.toRows)
private def box21995_13_gram278_right : Option (Grid 12) := box21995_13_gram278_rightRows.map Grid.ofRows
private theorem box21995_13_gram278_right_eq : splitChild? row21995Orientation.signs box21995_13_gram278_run0 0 0 1 11 (107004443824065) true = box21995_13_gram278_right := by decide +kernel

private def box21995_13_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram278_left.bind (run row21995Orientation.signs 6 0xb690738582b3b351b251b051))).map Grid.toRows)
private def box21995_13_gram279_run0 : Option (Grid 12) := box21995_13_gram279_run0Rows.map Grid.ofRows
private theorem box21995_13_gram279_run0_eq : (box21995_13_gram278_left.bind (run row21995Orientation.signs 6 0xb690738582b3b351b251b051)) = box21995_13_gram279_run0 := by decide +kernel

private theorem box21995_13_gram279_run : box21995_13_gram278_left.bind (run row21995Orientation.signs 6 0xb690738582b3b351b251b051) = box21995_13_gram279_run0 :=
  box21995_13_gram279_run0_eq

private def box21995_13_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram279_run0 0 0 0 5 (190163614053472) false).map Grid.toRows)
private def box21995_13_gram279_left : Option (Grid 12) := box21995_13_gram279_leftRows.map Grid.ofRows
private theorem box21995_13_gram279_left_eq : splitChild? row21995Orientation.signs box21995_13_gram279_run0 0 0 0 5 (190163614053472) false = box21995_13_gram279_left := by decide +kernel

private def box21995_13_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram279_run0 0 0 0 5 (190163614053472) true).map Grid.toRows)
private def box21995_13_gram279_right : Option (Grid 12) := box21995_13_gram279_rightRows.map Grid.ofRows
private theorem box21995_13_gram279_right_eq : splitChild? row21995Orientation.signs box21995_13_gram279_run0 0 0 0 5 (190163614053472) true = box21995_13_gram279_right := by decide +kernel

private def box21995_13_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram279_left.bind (run row21995Orientation.signs 32 0xb283b253b3828271813071baa16482b361b2b7627652b732a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram280_run0 : Option (Grid 12) := box21995_13_gram280_run0Rows.map Grid.ofRows
private theorem box21995_13_gram280_run0_eq : (box21995_13_gram279_left.bind (run row21995Orientation.signs 32 0xb283b253b3828271813071baa16482b361b2b7627652b732a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram280_run0 := by decide +kernel

private def box21995_13_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram280_run0.bind (run row21995Orientation.signs 3 0xb283b253b382))).map Grid.toRows)
private def box21995_13_gram280_run32 : Option (Grid 12) := box21995_13_gram280_run32Rows.map Grid.ofRows
private theorem box21995_13_gram280_run32_eq : (box21995_13_gram280_run0.bind (run row21995Orientation.signs 3 0xb283b253b382)) = box21995_13_gram280_run32 := by decide +kernel

private theorem box21995_13_gram280_run : box21995_13_gram279_left.bind (run row21995Orientation.signs 35 0xb283b253b3828271813071baa16482b361b2b7627652b732a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram280_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xb283b253b3828271813071baa16482b361b2b7627652b732a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310 box21995_13_gram280_run0_eq (box21995_13_gram280_run32_eq)

def box21995_13_gram280 : Tree 12 := .close 35 0xb283b253b3828271813071baa16482b361b2b7627652b732a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram280_checked : box21995_13_gram280.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram279_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram280_run (by decide +kernel)

private def box21995_13_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram279_right.bind (run row21995Orientation.signs 32 0xb283b253b3828271813071baa16482b3815361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram281_run0 : Option (Grid 12) := box21995_13_gram281_run0Rows.map Grid.ofRows
private theorem box21995_13_gram281_run0_eq : (box21995_13_gram279_right.bind (run row21995Orientation.signs 32 0xb283b253b3828271813071baa16482b3815361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram281_run0 := by decide +kernel

private def box21995_13_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram281_run0.bind (run row21995Orientation.signs 4 0xb283b253b3828271))).map Grid.toRows)
private def box21995_13_gram281_run32 : Option (Grid 12) := box21995_13_gram281_run32Rows.map Grid.ofRows
private theorem box21995_13_gram281_run32_eq : (box21995_13_gram281_run0.bind (run row21995Orientation.signs 4 0xb283b253b3828271)) = box21995_13_gram281_run32 := by decide +kernel

private theorem box21995_13_gram281_run : box21995_13_gram279_right.bind (run row21995Orientation.signs 36 0xb283b253b3828271813071baa16482b3815361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram281_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb283b253b3828271813071baa16482b3815361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_13_gram281_run0_eq (box21995_13_gram281_run32_eq)

def box21995_13_gram281 : Tree 12 := .close 36 0xb283b253b3828271813071baa16482b3815361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram281_checked : box21995_13_gram281.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram279_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram281_run (by decide +kernel)

def box21995_13_gram279 : Tree 12 := .split 6 0xb690738582b3b351b251b051 0 5 (190163614053472) box21995_13_gram280 box21995_13_gram281
private theorem box21995_13_gram279_checked : box21995_13_gram279.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram278_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram279_run box21995_13_gram279_left_eq box21995_13_gram279_right_eq box21995_13_gram280_checked box21995_13_gram281_checked

private def box21995_13_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram278_right.bind (run row21995Orientation.signs 10 0xb69060b2b69082b360b2b690b3107385b251b051))).map Grid.toRows)
private def box21995_13_gram282_run0 : Option (Grid 12) := box21995_13_gram282_run0Rows.map Grid.ofRows
private theorem box21995_13_gram282_run0_eq : (box21995_13_gram278_right.bind (run row21995Orientation.signs 10 0xb69060b2b69082b360b2b690b3107385b251b051)) = box21995_13_gram282_run0 := by decide +kernel

private theorem box21995_13_gram282_run : box21995_13_gram278_right.bind (run row21995Orientation.signs 10 0xb69060b2b69082b360b2b690b3107385b251b051) = box21995_13_gram282_run0 :=
  box21995_13_gram282_run0_eq

private def box21995_13_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram282_run0 0 0 0 5 (190163614053472) false).map Grid.toRows)
private def box21995_13_gram282_left : Option (Grid 12) := box21995_13_gram282_leftRows.map Grid.ofRows
private theorem box21995_13_gram282_left_eq : splitChild? row21995Orientation.signs box21995_13_gram282_run0 0 0 0 5 (190163614053472) false = box21995_13_gram282_left := by decide +kernel

private def box21995_13_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram282_run0 0 0 0 5 (190163614053472) true).map Grid.toRows)
private def box21995_13_gram282_right : Option (Grid 12) := box21995_13_gram282_rightRows.map Grid.ofRows
private theorem box21995_13_gram282_right_eq : splitChild? row21995Orientation.signs box21995_13_gram282_run0 0 0 0 5 (190163614053472) true = box21995_13_gram282_right := by decide +kernel

private def box21995_13_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram282_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a1b071baa187a087a164a2b380b3a8b261b2b7627052b73275327621a6b0b6907120b3103210a3b8a087738585b382b380b390838053a8b261b2a0b260b2705275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram283_run0 : Option (Grid 12) := box21995_13_gram283_run0Rows.map Grid.ofRows
private theorem box21995_13_gram283_run0_eq : (box21995_13_gram282_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a1b071baa187a087a164a2b380b3a8b261b2b7627052b73275327621a6b0b6907120b3103210a3b8a087738585b382b380b390838053a8b261b2a0b260b2705275327132b351b251b051325021505310)) = box21995_13_gram283_run0 := by decide +kernel

private def box21995_13_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram283_run0.bind (run row21995Orientation.signs 12 0xa072a2b1a0b1a271a1b071baa187a087a164a2b380b3a8b2))).map Grid.toRows)
private def box21995_13_gram283_run32 : Option (Grid 12) := box21995_13_gram283_run32Rows.map Grid.ofRows
private theorem box21995_13_gram283_run32_eq : (box21995_13_gram283_run0.bind (run row21995Orientation.signs 12 0xa072a2b1a0b1a271a1b071baa187a087a164a2b380b3a8b2)) = box21995_13_gram283_run32 := by decide +kernel

private theorem box21995_13_gram283_run : box21995_13_gram282_left.bind (run row21995Orientation.signs 44 0xa072a2b1a0b1a271a1b071baa187a087a164a2b380b3a8b261b2b7627052b73275327621a6b0b6907120b3103210a3b8a087738585b382b380b390838053a8b261b2a0b260b2705275327132b351b251b051325021505310) = box21995_13_gram283_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xa072a2b1a0b1a271a1b071baa187a087a164a2b380b3a8b261b2b7627052b73275327621a6b0b6907120b3103210a3b8a087738585b382b380b390838053a8b261b2a0b260b2705275327132b351b251b051325021505310 box21995_13_gram283_run0_eq (box21995_13_gram283_run32_eq)

def box21995_13_gram283 : Tree 12 := .close 44 0xa072a2b1a0b1a271a1b071baa187a087a164a2b380b3a8b261b2b7627052b73275327621a6b0b6907120b3103210a3b8a087738585b382b380b390838053a8b261b2a0b260b2705275327132b351b251b051325021505310
private theorem box21995_13_gram283_checked : box21995_13_gram283.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram282_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram283_run (by decide +kernel)

private def box21995_13_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram282_right.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa1648253815361b2b7627652b732a6b0b69071203210a087738585b380b390838053a8b265b2a0b260b270527532b351b251325021505310))).map Grid.toRows)
private def box21995_13_gram284_run0 : Option (Grid 12) := box21995_13_gram284_run0Rows.map Grid.ofRows
private theorem box21995_13_gram284_run0_eq : (box21995_13_gram282_right.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa1648253815361b2b7627652b732a6b0b69071203210a087738585b380b390838053a8b265b2a0b260b270527532b351b251325021505310)) = box21995_13_gram284_run0 := by decide +kernel

private def box21995_13_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram284_run0.bind (run row21995Orientation.signs 1 0xb283))).map Grid.toRows)
private def box21995_13_gram284_run32 : Option (Grid 12) := box21995_13_gram284_run32Rows.map Grid.ofRows
private theorem box21995_13_gram284_run32_eq : (box21995_13_gram284_run0.bind (run row21995Orientation.signs 1 0xb283)) = box21995_13_gram284_run32 := by decide +kernel

private theorem box21995_13_gram284_run : box21995_13_gram282_right.bind (run row21995Orientation.signs 33 0xb283b253b382827171baa1648253815361b2b7627652b732a6b0b69071203210a087738585b380b390838053a8b265b2a0b260b270527532b351b251325021505310) = box21995_13_gram284_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xb283b253b382827171baa1648253815361b2b7627652b732a6b0b69071203210a087738585b380b390838053a8b265b2a0b260b270527532b351b251325021505310 box21995_13_gram284_run0_eq (box21995_13_gram284_run32_eq)

def box21995_13_gram284 : Tree 12 := .close 33 0xb283b253b382827171baa1648253815361b2b7627652b732a6b0b69071203210a087738585b380b390838053a8b265b2a0b260b270527532b351b251325021505310
private theorem box21995_13_gram284_checked : box21995_13_gram284.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram282_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram284_run (by decide +kernel)

def box21995_13_gram282 : Tree 12 := .split 10 0xb69060b2b69082b360b2b690b3107385b251b051 0 5 (190163614053472) box21995_13_gram283 box21995_13_gram284
private theorem box21995_13_gram282_checked : box21995_13_gram282.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram278_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram282_run box21995_13_gram282_left_eq box21995_13_gram282_right_eq box21995_13_gram283_checked box21995_13_gram284_checked

def box21995_13_gram278 : Tree 12 := .split 8 0x75327032321073859083805321505310 1 11 (107004443824065) box21995_13_gram279 box21995_13_gram282
private theorem box21995_13_gram278_checked : box21995_13_gram278.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram277_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram278_run box21995_13_gram278_left_eq box21995_13_gram278_right_eq box21995_13_gram279_checked box21995_13_gram282_checked

private def box21995_13_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram277_right.bind (run row21995Orientation.signs 12 0xb690b46060b27032b690321090838053b251b05121505310))).map Grid.toRows)
private def box21995_13_gram285_run0 : Option (Grid 12) := box21995_13_gram285_run0Rows.map Grid.ofRows
private theorem box21995_13_gram285_run0_eq : (box21995_13_gram277_right.bind (run row21995Orientation.signs 12 0xb690b46060b27032b690321090838053b251b05121505310)) = box21995_13_gram285_run0 := by decide +kernel

private theorem box21995_13_gram285_run : box21995_13_gram277_right.bind (run row21995Orientation.signs 12 0xb690b46060b27032b690321090838053b251b05121505310) = box21995_13_gram285_run0 :=
  box21995_13_gram285_run0_eq

private def box21995_13_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram285_run0 0 0 1 11 (107004443824065) false).map Grid.toRows)
private def box21995_13_gram285_left : Option (Grid 12) := box21995_13_gram285_leftRows.map Grid.ofRows
private theorem box21995_13_gram285_left_eq : splitChild? row21995Orientation.signs box21995_13_gram285_run0 0 0 1 11 (107004443824065) false = box21995_13_gram285_left := by decide +kernel

private def box21995_13_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram285_run0 0 0 1 11 (107004443824065) true).map Grid.toRows)
private def box21995_13_gram285_right : Option (Grid 12) := box21995_13_gram285_rightRows.map Grid.ofRows
private theorem box21995_13_gram285_right_eq : splitChild? row21995Orientation.signs box21995_13_gram285_run0 0 0 1 11 (107004443824065) true = box21995_13_gram285_right := by decide +kernel

private def box21995_13_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram285_left.bind (run row21995Orientation.signs 19 0x738585b382b3849360b240b1435143b0b690b4609460b310a3b8a8b260b254b140b1b251b051))).map Grid.toRows)
private def box21995_13_gram286_run0 : Option (Grid 12) := box21995_13_gram286_run0Rows.map Grid.ofRows
private theorem box21995_13_gram286_run0_eq : (box21995_13_gram285_left.bind (run row21995Orientation.signs 19 0x738585b382b3849360b240b1435143b0b690b4609460b310a3b8a8b260b254b140b1b251b051)) = box21995_13_gram286_run0 := by decide +kernel

private theorem box21995_13_gram286_run : box21995_13_gram285_left.bind (run row21995Orientation.signs 19 0x738585b382b3849360b240b1435143b0b690b4609460b310a3b8a8b260b254b140b1b251b051) = box21995_13_gram286_run0 :=
  box21995_13_gram286_run0_eq

private def box21995_13_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram286_run0 0 0 0 5 (195534005991215) false).map Grid.toRows)
private def box21995_13_gram286_left : Option (Grid 12) := box21995_13_gram286_leftRows.map Grid.ofRows
private theorem box21995_13_gram286_left_eq : splitChild? row21995Orientation.signs box21995_13_gram286_run0 0 0 0 5 (195534005991215) false = box21995_13_gram286_left := by decide +kernel

private def box21995_13_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram286_run0 0 0 0 5 (195534005991215) true).map Grid.toRows)
private def box21995_13_gram286_right : Option (Grid 12) := box21995_13_gram286_rightRows.map Grid.ofRows
private theorem box21995_13_gram286_right_eq : splitChild? row21995Orientation.signs box21995_13_gram286_run0 0 0 0 5 (195534005991215) true = box21995_13_gram286_right := by decide +kernel

private def box21995_13_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram286_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a094a164a0649083a8b261b260b2b76276527052b732753240b1a6b0b4a0b690b49094607120b3103210a087738598b385b3a2b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram287_run0 : Option (Grid 12) := box21995_13_gram287_run0Rows.map Grid.ofRows
private theorem box21995_13_gram287_run0_eq : (box21995_13_gram286_left.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a094a164a0649083a8b261b260b2b76276527052b732753240b1a6b0b4a0b690b49094607120b3103210a087738598b385b3a2b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_13_gram287_run0 := by decide +kernel

private def box21995_13_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram287_run0.bind (run row21995Orientation.signs 28 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a094a164a0649083a8b261b260b2b76276527052b7327532))).map Grid.toRows)
private def box21995_13_gram287_run32 : Option (Grid 12) := box21995_13_gram287_run32Rows.map Grid.ofRows
private theorem box21995_13_gram287_run32_eq : (box21995_13_gram287_run0.bind (run row21995Orientation.signs 28 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a094a164a0649083a8b261b260b2b76276527052b7327532)) = box21995_13_gram287_run32 := by decide +kernel

private theorem box21995_13_gram287_run : box21995_13_gram286_left.bind (run row21995Orientation.signs 60 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a094a164a0649083a8b261b260b2b76276527052b732753240b1a6b0b4a0b690b49094607120b3103210a087738598b385b3a2b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_13_gram287_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a094a164a0649083a8b261b260b2b76276527052b732753240b1a6b0b4a0b690b49094607120b3103210a087738598b385b3a2b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_13_gram287_run0_eq (box21995_13_gram287_run32_eq)

def box21995_13_gram287 : Tree 12 := .close 60 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a094a164a0649083a8b261b260b2b76276527052b732753240b1a6b0b4a0b690b49094607120b3103210a087738598b385b3a2b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_13_gram287_checked : box21995_13_gram287.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram286_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram287_run (by decide +kernel)

private def box21995_13_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram286_right.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a194a094a164a06480b3908360b2b7627052a842b732753284b142b140b1849191b061b0b4a0b690a690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram288_run0 : Option (Grid 12) := box21995_13_gram288_run0Rows.map Grid.ofRows
private theorem box21995_13_gram288_run0_eq : (box21995_13_gram286_right.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a194a094a164a06480b3908360b2b7627052a842b732753284b142b140b1849191b061b0b4a0b690a690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_13_gram288_run0 := by decide +kernel

private def box21995_13_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram288_run0.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a194a094a164a06480b3908360b2b7627052a842b732753284b142b140b1849191b061b0b4a0))).map Grid.toRows)
private def box21995_13_gram288_run32 : Option (Grid 12) := box21995_13_gram288_run32Rows.map Grid.ofRows
private theorem box21995_13_gram288_run32_eq : (box21995_13_gram288_run0.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a194a094a164a06480b3908360b2b7627052a842b732753284b142b140b1849191b061b0b4a0)) = box21995_13_gram288_run32 := by decide +kernel

private def box21995_13_gram288_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram288_run32.bind (run row21995Orientation.signs 3 0xa06460a2a072))).map Grid.toRows)
private def box21995_13_gram288_run64 : Option (Grid 12) := box21995_13_gram288_run64Rows.map Grid.ofRows
private theorem box21995_13_gram288_run64_eq : (box21995_13_gram288_run32.bind (run row21995Orientation.signs 3 0xa06460a2a072)) = box21995_13_gram288_run64 := by decide +kernel

private theorem box21995_13_gram288_run : box21995_13_gram286_right.bind (run row21995Orientation.signs 67 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a194a094a164a06480b3908360b2b7627052a842b732753284b142b140b1849191b061b0b4a0b690a690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_13_gram288_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a194a094a164a06480b3908360b2b7627052a842b732753284b142b140b1849191b061b0b4a0b690a690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_13_gram288_run0_eq (run_from_eq row21995Orientation.signs 32 3 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a194a094a164a06480b3908360b2b7627052a842b732753284b142b140b1849191b061b0b4a0 box21995_13_gram288_run32_eq (box21995_13_gram288_run64_eq))

def box21995_13_gram288 : Tree 12 := .close 67 0xa06460a2a072a642a2b142b1a0b140b1a271a6b0a1b0b4a0b690b46071baa087a194a094a164a06480b3908360b2b7627052a842b732753284b142b140b1849191b061b0b4a0b690a690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_13_gram288_checked : box21995_13_gram288.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram286_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram288_run (by decide +kernel)

def box21995_13_gram286 : Tree 12 := .split 19 0x738585b382b3849360b240b1435143b0b690b4609460b310a3b8a8b260b254b140b1b251b051 0 5 (195534005991215) box21995_13_gram287 box21995_13_gram288
private theorem box21995_13_gram286_checked : box21995_13_gram286.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram285_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram286_run box21995_13_gram286_left_eq box21995_13_gram286_right_eq box21995_13_gram287_checked box21995_13_gram288_checked

private def box21995_13_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram285_right.bind (run row21995Orientation.signs 21 0x40b1b46040b1b46040b1b46040b1b690b46060b240b1b690b46082b360b2b690b310738560b2b251b051))).map Grid.toRows)
private def box21995_13_gram289_run0 : Option (Grid 12) := box21995_13_gram289_run0Rows.map Grid.ofRows
private theorem box21995_13_gram289_run0_eq : (box21995_13_gram285_right.bind (run row21995Orientation.signs 21 0x40b1b46040b1b46040b1b46040b1b690b46060b240b1b690b46082b360b2b690b310738560b2b251b051)) = box21995_13_gram289_run0 := by decide +kernel

private theorem box21995_13_gram289_run : box21995_13_gram285_right.bind (run row21995Orientation.signs 21 0x40b1b46040b1b46040b1b46040b1b690b46060b240b1b690b46082b360b2b690b310738560b2b251b051) = box21995_13_gram289_run0 :=
  box21995_13_gram289_run0_eq

private def box21995_13_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram289_run0 0 0 0 5 (195534005991215) false).map Grid.toRows)
private def box21995_13_gram289_left : Option (Grid 12) := box21995_13_gram289_leftRows.map Grid.ofRows
private theorem box21995_13_gram289_left_eq : splitChild? row21995Orientation.signs box21995_13_gram289_run0 0 0 0 5 (195534005991215) false = box21995_13_gram289_left := by decide +kernel

private def box21995_13_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram289_run0 0 0 0 5 (195534005991215) true).map Grid.toRows)
private def box21995_13_gram289_right : Option (Grid 12) := box21995_13_gram289_rightRows.map Grid.ofRows
private theorem box21995_13_gram289_right_eq : splitChild? row21995Orientation.signs box21995_13_gram289_run0 0 0 0 5 (195534005991215) true = box21995_13_gram289_right := by decide +kernel

private def box21995_13_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram289_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a2b0a1b071baa087a194a094a164a06480b3a8b261b2b76276527052b7327532a6b091b0b69094607120b3103210a087738585b382b380b390838053a8b265b2a0b260b240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram290_run0 : Option (Grid 12) := box21995_13_gram290_run0Rows.map Grid.ofRows
private theorem box21995_13_gram290_run0_eq : (box21995_13_gram289_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a2b0a1b071baa087a194a094a164a06480b3a8b261b2b76276527052b7327532a6b091b0b69094607120b3103210a087738585b382b380b390838053a8b265b2a0b260b240b1b351b251b051b460325021505310)) = box21995_13_gram290_run0 := by decide +kernel

private def box21995_13_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram290_run0.bind (run row21995Orientation.signs 14 0xa072a2b1a0b1a271a2b0a1b071baa087a194a094a164a06480b3a8b2))).map Grid.toRows)
private def box21995_13_gram290_run32 : Option (Grid 12) := box21995_13_gram290_run32Rows.map Grid.ofRows
private theorem box21995_13_gram290_run32_eq : (box21995_13_gram290_run0.bind (run row21995Orientation.signs 14 0xa072a2b1a0b1a271a2b0a1b071baa087a194a094a164a06480b3a8b2)) = box21995_13_gram290_run32 := by decide +kernel

private theorem box21995_13_gram290_run : box21995_13_gram289_left.bind (run row21995Orientation.signs 46 0xa072a2b1a0b1a271a2b0a1b071baa087a194a094a164a06480b3a8b261b2b76276527052b7327532a6b091b0b69094607120b3103210a087738585b382b380b390838053a8b265b2a0b260b240b1b351b251b051b460325021505310) = box21995_13_gram290_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xa072a2b1a0b1a271a2b0a1b071baa087a194a094a164a06480b3a8b261b2b76276527052b7327532a6b091b0b69094607120b3103210a087738585b382b380b390838053a8b265b2a0b260b240b1b351b251b051b460325021505310 box21995_13_gram290_run0_eq (box21995_13_gram290_run32_eq)

def box21995_13_gram290 : Tree 12 := .close 46 0xa072a2b1a0b1a271a2b0a1b071baa087a194a094a164a06480b3a8b261b2b76276527052b7327532a6b091b0b69094607120b3103210a087738585b382b380b390838053a8b265b2a0b260b240b1b351b251b051b460325021505310
private theorem box21995_13_gram290_checked : box21995_13_gram290.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram289_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram290_run (by decide +kernel)

private def box21995_13_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram289_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b76276527052b7327532713274b140b191b061b0b4a0b690a690b4909460b7207120b3103210a087738585b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram291_run0 : Option (Grid 12) := box21995_13_gram291_run0Rows.map Grid.ofRows
private theorem box21995_13_gram291_run0_eq : (box21995_13_gram289_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b76276527052b7327532713274b140b191b061b0b4a0b690a690b4909460b7207120b3103210a087738585b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_13_gram291_run0 := by decide +kernel

private def box21995_13_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram291_run0.bind (run row21995Orientation.signs 23 0xa7b1b7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b76276527052b7327532713274b1))).map Grid.toRows)
private def box21995_13_gram291_run32 : Option (Grid 12) := box21995_13_gram291_run32Rows.map Grid.ofRows
private theorem box21995_13_gram291_run32_eq : (box21995_13_gram291_run0.bind (run row21995Orientation.signs 23 0xa7b1b7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b76276527052b7327532713274b1)) = box21995_13_gram291_run32 := by decide +kernel

private theorem box21995_13_gram291_run : box21995_13_gram289_right.bind (run row21995Orientation.signs 55 0xa7b1b7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b76276527052b7327532713274b140b191b061b0b4a0b690a690b4909460b7207120b3103210a087738585b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_13_gram291_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0xa7b1b7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b76276527052b7327532713274b140b191b061b0b4a0b690a690b4909460b7207120b3103210a087738585b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_13_gram291_run0_eq (box21995_13_gram291_run32_eq)

def box21995_13_gram291 : Tree 12 := .close 55 0xa7b1b7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b76276527052b7327532713274b140b191b061b0b4a0b690a690b4909460b7207120b3103210a087738585b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_13_gram291_checked : box21995_13_gram291.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram289_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram291_run (by decide +kernel)

def box21995_13_gram289 : Tree 12 := .split 21 0x40b1b46040b1b46040b1b46040b1b690b46060b240b1b690b46082b360b2b690b310738560b2b251b051 0 5 (195534005991215) box21995_13_gram290 box21995_13_gram291
private theorem box21995_13_gram289_checked : box21995_13_gram289.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram285_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram289_run box21995_13_gram289_left_eq box21995_13_gram289_right_eq box21995_13_gram290_checked box21995_13_gram291_checked

def box21995_13_gram285 : Tree 12 := .split 12 0xb690b46060b27032b690321090838053b251b05121505310 1 11 (107004443824065) box21995_13_gram286 box21995_13_gram289
private theorem box21995_13_gram285_checked : box21995_13_gram285.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram277_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram285_run box21995_13_gram285_left_eq box21995_13_gram285_right_eq box21995_13_gram286_checked box21995_13_gram289_checked

def box21995_13_gram277 : Tree 12 := .split 3 0x98b3b310b051 0 5 (192848810022344) box21995_13_gram278 box21995_13_gram285
theorem box21995_13_gram277_checked : box21995_13_gram277.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram276_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram277_run box21995_13_gram277_left_eq box21995_13_gram277_right_eq box21995_13_gram278_checked box21995_13_gram285_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
