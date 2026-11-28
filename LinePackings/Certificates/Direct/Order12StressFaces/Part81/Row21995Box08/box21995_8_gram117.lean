module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

/-! # Gram checks for row 21995 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram101_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_8_gram117_run0 : Option (Grid 12) := box21995_8_gram117_run0Rows.map Grid.ofRows
private theorem box21995_8_gram117_run0_eq : (box21995_8_gram101_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_8_gram117_run0 := by decide +kernel

private theorem box21995_8_gram117_run : box21995_8_gram101_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_8_gram117_run0 :=
  box21995_8_gram117_run0_eq

private def box21995_8_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram117_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box21995_8_gram117_left : Option (Grid 12) := box21995_8_gram117_leftRows.map Grid.ofRows
private theorem box21995_8_gram117_left_eq : splitChild? row21995Orientation.signs box21995_8_gram117_run0 0 0 0 5 (196362625661373) false = box21995_8_gram117_left := by decide +kernel

private def box21995_8_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram117_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box21995_8_gram117_right : Option (Grid 12) := box21995_8_gram117_rightRows.map Grid.ofRows
private theorem box21995_8_gram117_right_eq : splitChild? row21995Orientation.signs box21995_8_gram117_run0 0 0 0 5 (196362625661373) true = box21995_8_gram117_right := by decide +kernel

private theorem box21995_8_gram118_run : box21995_8_gram117_left.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram117_left :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram117_left

private def box21995_8_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram117_left 0 0 1 11 (108894364977537) false).map Grid.toRows)
private def box21995_8_gram118_left : Option (Grid 12) := box21995_8_gram118_leftRows.map Grid.ofRows
private theorem box21995_8_gram118_left_eq : splitChild? row21995Orientation.signs box21995_8_gram117_left 0 0 1 11 (108894364977537) false = box21995_8_gram118_left := by decide +kernel

private def box21995_8_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram117_left 0 0 1 11 (108894364977537) true).map Grid.toRows)
private def box21995_8_gram118_right : Option (Grid 12) := box21995_8_gram118_rightRows.map Grid.ofRows
private theorem box21995_8_gram118_right_eq : splitChild? row21995Orientation.signs box21995_8_gram117_left 0 0 1 11 (108894364977537) true = box21995_8_gram118_right := by decide +kernel

private def box21995_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram118_left.bind (run row21995Orientation.signs 2 0x738585b1))).map Grid.toRows)
private def box21995_8_gram119_run0 : Option (Grid 12) := box21995_8_gram119_run0Rows.map Grid.ofRows
private theorem box21995_8_gram119_run0_eq : (box21995_8_gram118_left.bind (run row21995Orientation.signs 2 0x738585b1)) = box21995_8_gram119_run0 := by decide +kernel

private theorem box21995_8_gram119_run : box21995_8_gram118_left.bind (run row21995Orientation.signs 2 0x738585b1) = box21995_8_gram119_run0 :=
  box21995_8_gram119_run0_eq

private def box21995_8_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram119_run0 0 0 0 5 (190987535341605) false).map Grid.toRows)
private def box21995_8_gram119_left : Option (Grid 12) := box21995_8_gram119_leftRows.map Grid.ofRows
private theorem box21995_8_gram119_left_eq : splitChild? row21995Orientation.signs box21995_8_gram119_run0 0 0 0 5 (190987535341605) false = box21995_8_gram119_left := by decide +kernel

private def box21995_8_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram119_run0 0 0 0 5 (190987535341605) true).map Grid.toRows)
private def box21995_8_gram119_right : Option (Grid 12) := box21995_8_gram119_rightRows.map Grid.ofRows
private theorem box21995_8_gram119_right_eq : splitChild? row21995Orientation.signs box21995_8_gram119_run0 0 0 0 5 (190987535341605) true = box21995_8_gram119_right := by decide +kernel

private def box21995_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram119_left.bind (run row21995Orientation.signs 32 0xb17575b471b4b7a474b154b1b781b471b46074ba71647642b732753274b1b781b4514231403174ba738543757194b73275325471435174ba97b87385719461b27652b732753274b154b142b1b781b46074ba97b873857194b7327532b690b460946074ba97b8738560b2b7327532b781b690b460738565b260b27532713291b0b690b72071203210738598b39083805370537032b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram120_run0 : Option (Grid 12) := box21995_8_gram120_run0Rows.map Grid.ofRows
private theorem box21995_8_gram120_run0_eq : (box21995_8_gram119_left.bind (run row21995Orientation.signs 32 0xb17575b471b4b7a474b154b1b781b471b46074ba71647642b732753274b1b781b4514231403174ba738543757194b73275325471435174ba97b87385719461b27652b732753274b154b142b1b781b46074ba97b873857194b7327532b690b460946074ba97b8738560b2b7327532b781b690b460738565b260b27532713291b0b690b72071203210738598b39083805370537032b351b251b05121505310)) = box21995_8_gram120_run0 := by decide +kernel

private def box21995_8_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram120_run0.bind (run row21995Orientation.signs 32 0xb17575b471b4b7a474b154b1b781b471b46074ba71647642b732753274b1b781b4514231403174ba738543757194b73275325471435174ba97b87385719461b27652b732753274b154b142b1b781b46074ba97b873857194b7327532b690))).map Grid.toRows)
private def box21995_8_gram120_run32 : Option (Grid 12) := box21995_8_gram120_run32Rows.map Grid.ofRows
private theorem box21995_8_gram120_run32_eq : (box21995_8_gram120_run0.bind (run row21995Orientation.signs 32 0xb17575b471b4b7a474b154b1b781b471b46074ba71647642b732753274b1b781b4514231403174ba738543757194b73275325471435174ba97b87385719461b27652b732753274b154b142b1b781b46074ba97b873857194b7327532b690)) = box21995_8_gram120_run32 := by decide +kernel

private def box21995_8_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram120_run32.bind (run row21995Orientation.signs 15 0xb17575b471b4b7a474b154b1b781b471b46074ba71647642b732753274b1))).map Grid.toRows)
private def box21995_8_gram120_run64 : Option (Grid 12) := box21995_8_gram120_run64Rows.map Grid.ofRows
private theorem box21995_8_gram120_run64_eq : (box21995_8_gram120_run32.bind (run row21995Orientation.signs 15 0xb17575b471b4b7a474b154b1b781b471b46074ba71647642b732753274b1)) = box21995_8_gram120_run64 := by decide +kernel

private theorem box21995_8_gram120_run : box21995_8_gram119_left.bind (run row21995Orientation.signs 79 0xb17575b471b4b7a474b154b1b781b471b46074ba71647642b732753274b1b781b4514231403174ba738543757194b73275325471435174ba97b87385719461b27652b732753274b154b142b1b781b46074ba97b873857194b7327532b690b460946074ba97b8738560b2b7327532b781b690b460738565b260b27532713291b0b690b72071203210738598b39083805370537032b351b251b05121505310) = box21995_8_gram120_run64 :=
  run_from_eq row21995Orientation.signs 32 47 0xb17575b471b4b7a474b154b1b781b471b46074ba71647642b732753274b1b781b4514231403174ba738543757194b73275325471435174ba97b87385719461b27652b732753274b154b142b1b781b46074ba97b873857194b7327532b690b460946074ba97b8738560b2b7327532b781b690b460738565b260b27532713291b0b690b72071203210738598b39083805370537032b351b251b05121505310 box21995_8_gram120_run0_eq (run_from_eq row21995Orientation.signs 32 15 0xb17575b471b4b7a474b154b1b781b471b46074ba71647642b732753274b1b781b4514231403174ba738543757194b73275325471435174ba97b87385719461b27652b732753274b154b142b1b781b46074ba97b873857194b7327532b690 box21995_8_gram120_run32_eq (box21995_8_gram120_run64_eq))

def box21995_8_gram120 : Tree 12 := .close 79 0xb17575b471b4b7a474b154b1b781b471b46074ba71647642b732753274b1b781b4514231403174ba738543757194b73275325471435174ba97b87385719461b27652b732753274b154b142b1b781b46074ba97b873857194b7327532b690b460946074ba97b8738560b2b7327532b781b690b460738565b260b27532713291b0b690b72071203210738598b39083805370537032b351b251b05121505310
private theorem box21995_8_gram120_checked : box21995_8_gram120.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram119_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram120_run (by decide +kernel)

private def box21995_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram119_right.bind (run row21995Orientation.signs 32 0x40b1b46040b1b46040b1b46040b1b46040b1b690b46060b27532b6907385908360b27532b690b72071203210738598b39083805370537032b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram121_run0 : Option (Grid 12) := box21995_8_gram121_run0Rows.map Grid.ofRows
private theorem box21995_8_gram121_run0_eq : (box21995_8_gram119_right.bind (run row21995Orientation.signs 32 0x40b1b46040b1b46040b1b46040b1b46040b1b690b46060b27532b6907385908360b27532b690b72071203210738598b39083805370537032b351b251b05121505310)) = box21995_8_gram121_run0 := by decide +kernel

private def box21995_8_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram121_run0.bind (run row21995Orientation.signs 1 0x40b1))).map Grid.toRows)
private def box21995_8_gram121_run32 : Option (Grid 12) := box21995_8_gram121_run32Rows.map Grid.ofRows
private theorem box21995_8_gram121_run32_eq : (box21995_8_gram121_run0.bind (run row21995Orientation.signs 1 0x40b1)) = box21995_8_gram121_run32 := by decide +kernel

private theorem box21995_8_gram121_run : box21995_8_gram119_right.bind (run row21995Orientation.signs 33 0x40b1b46040b1b46040b1b46040b1b46040b1b690b46060b27532b6907385908360b27532b690b72071203210738598b39083805370537032b351b251b05121505310) = box21995_8_gram121_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x40b1b46040b1b46040b1b46040b1b46040b1b690b46060b27532b6907385908360b27532b690b72071203210738598b39083805370537032b351b251b05121505310 box21995_8_gram121_run0_eq (box21995_8_gram121_run32_eq)

private def box21995_8_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram121_run32 0 0 1 11 (106005587291555) false).map Grid.toRows)
private def box21995_8_gram121_left : Option (Grid 12) := box21995_8_gram121_leftRows.map Grid.ofRows
private theorem box21995_8_gram121_left_eq : splitChild? row21995Orientation.signs box21995_8_gram121_run32 0 0 1 11 (106005587291555) false = box21995_8_gram121_left := by decide +kernel

private def box21995_8_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram121_run32 0 0 1 11 (106005587291555) true).map Grid.toRows)
private def box21995_8_gram121_right : Option (Grid 12) := box21995_8_gram121_rightRows.map Grid.ofRows
private theorem box21995_8_gram121_right_eq : splitChild? row21995Orientation.signs box21995_8_gram121_run32 0 0 1 11 (106005587291555) true = box21995_8_gram121_right := by decide +kernel

private def box21995_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram121_left.bind (run row21995Orientation.signs 32 0xb1a7a187a1947194a164745371324351b741a6b091b0b460946074ba71ba97b87385a16498b385b3a0b39083a8b261b260b2b732753240b1a6b0b690b460b720b310a3b8a087738598b382b380b3a8b2a0b260b285b154b140b1b351b251b051))).map Grid.toRows)
private def box21995_8_gram122_run0 : Option (Grid 12) := box21995_8_gram122_run0Rows.map Grid.ofRows
private theorem box21995_8_gram122_run0_eq : (box21995_8_gram121_left.bind (run row21995Orientation.signs 32 0xb1a7a187a1947194a164745371324351b741a6b091b0b460946074ba71ba97b87385a16498b385b3a0b39083a8b261b260b2b732753240b1a6b0b690b460b720b310a3b8a087738598b382b380b3a8b2a0b260b285b154b140b1b351b251b051)) = box21995_8_gram122_run0 := by decide +kernel

private def box21995_8_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram122_run0.bind (run row21995Orientation.signs 16 0xb1a7a187a1947194a164745371324351b741a6b091b0b460946074ba71ba97b8))).map Grid.toRows)
private def box21995_8_gram122_run32 : Option (Grid 12) := box21995_8_gram122_run32Rows.map Grid.ofRows
private theorem box21995_8_gram122_run32_eq : (box21995_8_gram122_run0.bind (run row21995Orientation.signs 16 0xb1a7a187a1947194a164745371324351b741a6b091b0b460946074ba71ba97b8)) = box21995_8_gram122_run32 := by decide +kernel

private theorem box21995_8_gram122_run : box21995_8_gram121_left.bind (run row21995Orientation.signs 48 0xb1a7a187a1947194a164745371324351b741a6b091b0b460946074ba71ba97b87385a16498b385b3a0b39083a8b261b260b2b732753240b1a6b0b690b460b720b310a3b8a087738598b382b380b3a8b2a0b260b285b154b140b1b351b251b051) = box21995_8_gram122_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xb1a7a187a1947194a164745371324351b741a6b091b0b460946074ba71ba97b87385a16498b385b3a0b39083a8b261b260b2b732753240b1a6b0b690b460b720b310a3b8a087738598b382b380b3a8b2a0b260b285b154b140b1b351b251b051 box21995_8_gram122_run0_eq (box21995_8_gram122_run32_eq)

def box21995_8_gram122 : Tree 12 := .close 48 0xb1a7a187a1947194a164745371324351b741a6b091b0b460946074ba71ba97b87385a16498b385b3a0b39083a8b261b260b2b732753240b1a6b0b690b460b720b310a3b8a087738598b382b380b3a8b2a0b260b285b154b140b1b351b251b051
private theorem box21995_8_gram122_checked : box21995_8_gram122.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram121_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram122_run (by decide +kernel)

private def box21995_8_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram121_right.bind (run row21995Orientation.signs 32 0xa19771b5b7a497a4a194917491649754b453745361b243727532713254b142b1749197819471547143514231732191b0b690b46094608130951074ba97b873854375719498b385b380b3908360b2b732753254b140b191b0b690b4609460b720b31074ba97b8738598b385b360b2b73240b1b351b251b051b460))).map Grid.toRows)
private def box21995_8_gram123_run0 : Option (Grid 12) := box21995_8_gram123_run0Rows.map Grid.ofRows
private theorem box21995_8_gram123_run0_eq : (box21995_8_gram121_right.bind (run row21995Orientation.signs 32 0xa19771b5b7a497a4a194917491649754b453745361b243727532713254b142b1749197819471547143514231732191b0b690b46094608130951074ba97b873854375719498b385b380b3908360b2b732753254b140b191b0b690b4609460b720b31074ba97b8738598b385b360b2b73240b1b351b251b051b460)) = box21995_8_gram123_run0 := by decide +kernel

private def box21995_8_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram123_run0.bind (run row21995Orientation.signs 29 0xa19771b5b7a497a4a194917491649754b453745361b243727532713254b142b1749197819471547143514231732191b0b690b460946081309510))).map Grid.toRows)
private def box21995_8_gram123_run32 : Option (Grid 12) := box21995_8_gram123_run32Rows.map Grid.ofRows
private theorem box21995_8_gram123_run32_eq : (box21995_8_gram123_run0.bind (run row21995Orientation.signs 29 0xa19771b5b7a497a4a194917491649754b453745361b243727532713254b142b1749197819471547143514231732191b0b690b460946081309510)) = box21995_8_gram123_run32 := by decide +kernel

private theorem box21995_8_gram123_run : box21995_8_gram121_right.bind (run row21995Orientation.signs 61 0xa19771b5b7a497a4a194917491649754b453745361b243727532713254b142b1749197819471547143514231732191b0b690b46094608130951074ba97b873854375719498b385b380b3908360b2b732753254b140b191b0b690b4609460b720b31074ba97b8738598b385b360b2b73240b1b351b251b051b460) = box21995_8_gram123_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0xa19771b5b7a497a4a194917491649754b453745361b243727532713254b142b1749197819471547143514231732191b0b690b46094608130951074ba97b873854375719498b385b380b3908360b2b732753254b140b191b0b690b4609460b720b31074ba97b8738598b385b360b2b73240b1b351b251b051b460 box21995_8_gram123_run0_eq (box21995_8_gram123_run32_eq)

def box21995_8_gram123 : Tree 12 := .close 61 0xa19771b5b7a497a4a194917491649754b453745361b243727532713254b142b1749197819471547143514231732191b0b690b46094608130951074ba97b873854375719498b385b380b3908360b2b732753254b140b191b0b690b4609460b720b31074ba97b8738598b385b360b2b73240b1b351b251b051b460
private theorem box21995_8_gram123_checked : box21995_8_gram123.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram121_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram123_run (by decide +kernel)

def box21995_8_gram121 : Tree 12 := .split 33 0x40b1b46040b1b46040b1b46040b1b46040b1b690b46060b27532b6907385908360b27532b690b72071203210738598b39083805370537032b351b251b05121505310 1 11 (106005587291555) box21995_8_gram122 box21995_8_gram123
private theorem box21995_8_gram121_checked : box21995_8_gram121.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram119_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram121_run box21995_8_gram121_left_eq box21995_8_gram121_right_eq box21995_8_gram122_checked box21995_8_gram123_checked

def box21995_8_gram119 : Tree 12 := .split 2 0x738585b1 0 5 (190987535341605) box21995_8_gram120 box21995_8_gram121
private theorem box21995_8_gram119_checked : box21995_8_gram119.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram118_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram119_run box21995_8_gram119_left_eq box21995_8_gram119_right_eq box21995_8_gram120_checked box21995_8_gram121_checked

private def box21995_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram118_right.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_8_gram124_run0 : Option (Grid 12) := box21995_8_gram124_run0Rows.map Grid.ofRows
private theorem box21995_8_gram124_run0_eq : (box21995_8_gram118_right.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_8_gram124_run0 := by decide +kernel

private theorem box21995_8_gram124_run : box21995_8_gram118_right.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_8_gram124_run0 :=
  box21995_8_gram124_run0_eq

private def box21995_8_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram124_run0 0 0 0 5 (190987535341605) false).map Grid.toRows)
private def box21995_8_gram124_left : Option (Grid 12) := box21995_8_gram124_leftRows.map Grid.ofRows
private theorem box21995_8_gram124_left_eq : splitChild? row21995Orientation.signs box21995_8_gram124_run0 0 0 0 5 (190987535341605) false = box21995_8_gram124_left := by decide +kernel

private def box21995_8_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram124_run0 0 0 0 5 (190987535341605) true).map Grid.toRows)
private def box21995_8_gram124_right : Option (Grid 12) := box21995_8_gram124_rightRows.map Grid.ofRows
private theorem box21995_8_gram124_right_eq : splitChild? row21995Orientation.signs box21995_8_gram124_run0 0 0 0 5 (190987535341605) true = box21995_8_gram124_right := by decide +kernel

private def box21995_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram124_left.bind (run row21995Orientation.signs 32 0x64b0b41040baa0977054753254b140b17491978154719741b460946074ba7194b73254b140b17491b690b460946074ba97b8a087738560b2b732753291b0b690b460b72071203210738598b385b39083805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram125_run0 : Option (Grid 12) := box21995_8_gram125_run0Rows.map Grid.ofRows
private theorem box21995_8_gram125_run0_eq : (box21995_8_gram124_left.bind (run row21995Orientation.signs 32 0x64b0b41040baa0977054753254b140b17491978154719741b460946074ba7194b73254b140b17491b690b460946074ba97b8a087738560b2b732753291b0b690b460b72071203210738598b385b39083805360b27032b351b251b051325021505310)) = box21995_8_gram125_run0 := by decide +kernel

private def box21995_8_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram125_run0.bind (run row21995Orientation.signs 17 0x64b0b41040baa0977054753254b140b17491978154719741b460946074ba7194b732))).map Grid.toRows)
private def box21995_8_gram125_run32 : Option (Grid 12) := box21995_8_gram125_run32Rows.map Grid.ofRows
private theorem box21995_8_gram125_run32_eq : (box21995_8_gram125_run0.bind (run row21995Orientation.signs 17 0x64b0b41040baa0977054753254b140b17491978154719741b460946074ba7194b732)) = box21995_8_gram125_run32 := by decide +kernel

private theorem box21995_8_gram125_run : box21995_8_gram124_left.bind (run row21995Orientation.signs 49 0x64b0b41040baa0977054753254b140b17491978154719741b460946074ba7194b73254b140b17491b690b460946074ba97b8a087738560b2b732753291b0b690b460b72071203210738598b385b39083805360b27032b351b251b051325021505310) = box21995_8_gram125_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x64b0b41040baa0977054753254b140b17491978154719741b460946074ba7194b73254b140b17491b690b460946074ba97b8a087738560b2b732753291b0b690b460b72071203210738598b385b39083805360b27032b351b251b051325021505310 box21995_8_gram125_run0_eq (box21995_8_gram125_run32_eq)

def box21995_8_gram125 : Tree 12 := .close 49 0x64b0b41040baa0977054753254b140b17491978154719741b460946074ba7194b73254b140b17491b690b460946074ba97b8a087738560b2b732753291b0b690b460b72071203210738598b385b39083805360b27032b351b251b051325021505310
private theorem box21995_8_gram125_checked : box21995_8_gram125.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram124_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram125_run (by decide +kernel)

private def box21995_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram124_right.bind (run row21995Orientation.signs 32 0x74b1b781b471b741b46074ba719440b1b741b460946074ba97b874b140b1b690b46060b2b732713291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram126_run0 : Option (Grid 12) := box21995_8_gram126_run0Rows.map Grid.ofRows
private theorem box21995_8_gram126_run0_eq : (box21995_8_gram124_right.bind (run row21995Orientation.signs 32 0x74b1b781b471b741b46074ba719440b1b741b460946074ba97b874b140b1b690b46060b2b732713291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310)) = box21995_8_gram126_run0 := by decide +kernel

private def box21995_8_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram126_run0.bind (run row21995Orientation.signs 6 0x74b1b781b471b741b46074ba))).map Grid.toRows)
private def box21995_8_gram126_run32 : Option (Grid 12) := box21995_8_gram126_run32Rows.map Grid.ofRows
private theorem box21995_8_gram126_run32_eq : (box21995_8_gram126_run0.bind (run row21995Orientation.signs 6 0x74b1b781b471b741b46074ba)) = box21995_8_gram126_run32 := by decide +kernel

private theorem box21995_8_gram126_run : box21995_8_gram124_right.bind (run row21995Orientation.signs 38 0x74b1b781b471b741b46074ba719440b1b741b460946074ba97b874b140b1b690b46060b2b732713291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310) = box21995_8_gram126_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x74b1b781b471b741b46074ba719440b1b741b460946074ba97b874b140b1b690b46060b2b732713291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310 box21995_8_gram126_run0_eq (box21995_8_gram126_run32_eq)

def box21995_8_gram126 : Tree 12 := .close 38 0x74b1b781b471b741b46074ba719440b1b741b460946074ba97b874b140b1b690b46060b2b732713291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310
private theorem box21995_8_gram126_checked : box21995_8_gram126.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram124_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram126_run (by decide +kernel)

def box21995_8_gram124 : Tree 12 := .split 2 0xb690b051 0 5 (190987535341605) box21995_8_gram125 box21995_8_gram126
private theorem box21995_8_gram124_checked : box21995_8_gram124.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram118_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram124_run box21995_8_gram124_left_eq box21995_8_gram124_right_eq box21995_8_gram125_checked box21995_8_gram126_checked

def box21995_8_gram118 : Tree 12 := .split 0 0x0 1 11 (108894364977537) box21995_8_gram119 box21995_8_gram124
private theorem box21995_8_gram118_checked : box21995_8_gram118.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram117_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram118_run box21995_8_gram118_left_eq box21995_8_gram118_right_eq box21995_8_gram119_checked box21995_8_gram124_checked

private def box21995_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram117_right.bind (run row21995Orientation.signs 4 0x7385908380535310))).map Grid.toRows)
private def box21995_8_gram127_run0 : Option (Grid 12) := box21995_8_gram127_run0Rows.map Grid.ofRows
private theorem box21995_8_gram127_run0_eq : (box21995_8_gram117_right.bind (run row21995Orientation.signs 4 0x7385908380535310)) = box21995_8_gram127_run0 := by decide +kernel

private theorem box21995_8_gram127_run : box21995_8_gram117_right.bind (run row21995Orientation.signs 4 0x7385908380535310) = box21995_8_gram127_run0 :=
  box21995_8_gram127_run0_eq

private def box21995_8_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram127_run0 0 0 1 11 (108894364977537) false).map Grid.toRows)
private def box21995_8_gram127_left : Option (Grid 12) := box21995_8_gram127_leftRows.map Grid.ofRows
private theorem box21995_8_gram127_left_eq : splitChild? row21995Orientation.signs box21995_8_gram127_run0 0 0 1 11 (108894364977537) false = box21995_8_gram127_left := by decide +kernel

private def box21995_8_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram127_run0 0 0 1 11 (108894364977537) true).map Grid.toRows)
private def box21995_8_gram127_right : Option (Grid 12) := box21995_8_gram127_rightRows.map Grid.ofRows
private theorem box21995_8_gram127_right_eq : splitChild? row21995Orientation.signs box21995_8_gram127_run0 0 0 1 11 (108894364977537) true = box21995_8_gram127_right := by decide +kernel

private def box21995_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram127_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_8_gram128_run0 : Option (Grid 12) := box21995_8_gram128_run0Rows.map Grid.ofRows
private theorem box21995_8_gram128_run0_eq : (box21995_8_gram127_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_8_gram128_run0 := by decide +kernel

private theorem box21995_8_gram128_run : box21995_8_gram127_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_8_gram128_run0 :=
  box21995_8_gram128_run0_eq

private def box21995_8_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram128_run0 0 0 0 5 (201737715981140) false).map Grid.toRows)
private def box21995_8_gram128_left : Option (Grid 12) := box21995_8_gram128_leftRows.map Grid.ofRows
private theorem box21995_8_gram128_left_eq : splitChild? row21995Orientation.signs box21995_8_gram128_run0 0 0 0 5 (201737715981140) false = box21995_8_gram128_left := by decide +kernel

private def box21995_8_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram128_run0 0 0 0 5 (201737715981140) true).map Grid.toRows)
private def box21995_8_gram128_right : Option (Grid 12) := box21995_8_gram128_rightRows.map Grid.ofRows
private theorem box21995_8_gram128_right_eq : splitChild? row21995Orientation.signs box21995_8_gram128_run0 0 0 0 5 (201737715981140) true = box21995_8_gram128_right := by decide +kernel

private def box21995_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram128_left.bind (run row21995Orientation.signs 23 0x40b1b690b460b720a3b873859083a8b2b6907120321098b382b39083805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram129_run0 : Option (Grid 12) := box21995_8_gram129_run0Rows.map Grid.ofRows
private theorem box21995_8_gram129_run0_eq : (box21995_8_gram128_left.bind (run row21995Orientation.signs 23 0x40b1b690b460b720a3b873859083a8b2b6907120321098b382b39083805360b27032b351b251b051325021505310)) = box21995_8_gram129_run0 := by decide +kernel

private theorem box21995_8_gram129_run : box21995_8_gram128_left.bind (run row21995Orientation.signs 23 0x40b1b690b460b720a3b873859083a8b2b6907120321098b382b39083805360b27032b351b251b051325021505310) = box21995_8_gram129_run0 :=
  box21995_8_gram129_run0_eq

private def box21995_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram129_run0 0 0 1 11 (106005587291555) false).map Grid.toRows)
private def box21995_8_gram129_left : Option (Grid 12) := box21995_8_gram129_leftRows.map Grid.ofRows
private theorem box21995_8_gram129_left_eq : splitChild? row21995Orientation.signs box21995_8_gram129_run0 0 0 1 11 (106005587291555) false = box21995_8_gram129_left := by decide +kernel

private def box21995_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram129_run0 0 0 1 11 (106005587291555) true).map Grid.toRows)
private def box21995_8_gram129_right : Option (Grid 12) := box21995_8_gram129_rightRows.map Grid.ofRows
private theorem box21995_8_gram129_right_eq : splitChild? row21995Orientation.signs box21995_8_gram129_run0 0 0 1 11 (106005587291555) true = box21995_8_gram129_right := by decide +kernel

private def box21995_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram129_left.bind (run row21995Orientation.signs 32 0xa751a531a32171baa3b8a18771a4a194b732a132a5b1a3b1a8917491b781978191b0946074ba71ba97b8a3b8a1b57385a16498b3a5b385b3a2b390838153a8b261b260b2b73240b1a6b0b690b460b310738598b382b3a0b3a0b260b285b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_8_gram130_run0 : Option (Grid 12) := box21995_8_gram130_run0Rows.map Grid.ofRows
private theorem box21995_8_gram130_run0_eq : (box21995_8_gram129_left.bind (run row21995Orientation.signs 32 0xa751a531a32171baa3b8a18771a4a194b732a132a5b1a3b1a8917491b781978191b0946074ba71ba97b8a3b8a1b57385a16498b3a5b385b3a2b390838153a8b261b260b2b73240b1a6b0b690b460b310738598b382b3a0b3a0b260b285b140b1b351b251b051b460)) = box21995_8_gram130_run0 := by decide +kernel

private def box21995_8_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram130_run0.bind (run row21995Orientation.signs 20 0xa751a531a32171baa3b8a18771a4a194b732a132a5b1a3b1a8917491b781978191b0946074ba71ba))).map Grid.toRows)
private def box21995_8_gram130_run32 : Option (Grid 12) := box21995_8_gram130_run32Rows.map Grid.ofRows
private theorem box21995_8_gram130_run32_eq : (box21995_8_gram130_run0.bind (run row21995Orientation.signs 20 0xa751a531a32171baa3b8a18771a4a194b732a132a5b1a3b1a8917491b781978191b0946074ba71ba)) = box21995_8_gram130_run32 := by decide +kernel

private theorem box21995_8_gram130_run : box21995_8_gram129_left.bind (run row21995Orientation.signs 52 0xa751a531a32171baa3b8a18771a4a194b732a132a5b1a3b1a8917491b781978191b0946074ba71ba97b8a3b8a1b57385a16498b3a5b385b3a2b390838153a8b261b260b2b73240b1a6b0b690b460b310738598b382b3a0b3a0b260b285b140b1b351b251b051b460) = box21995_8_gram130_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xa751a531a32171baa3b8a18771a4a194b732a132a5b1a3b1a8917491b781978191b0946074ba71ba97b8a3b8a1b57385a16498b3a5b385b3a2b390838153a8b261b260b2b73240b1a6b0b690b460b310738598b382b3a0b3a0b260b285b140b1b351b251b051b460 box21995_8_gram130_run0_eq (box21995_8_gram130_run32_eq)

def box21995_8_gram130 : Tree 12 := .close 52 0xa751a531a32171baa3b8a18771a4a194b732a132a5b1a3b1a8917491b781978191b0946074ba71ba97b8a3b8a1b57385a16498b3a5b385b3a2b390838153a8b261b260b2b73240b1a6b0b690b460b310738598b382b3a0b3a0b260b285b140b1b351b251b051b460
private theorem box21995_8_gram130_checked : box21995_8_gram130.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram129_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram130_run (by decide +kernel)

private def box21995_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram129_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a4a19471948153b7327132a8917491978191b0b460946074ba73857194a16498b385b3908361b260b2b73240b17491b690a690b4609460b31074ba97b8738598b385b3a0b3a0b260b2b73240b1b351b251b05191b0b460))).map Grid.toRows)
private def box21995_8_gram131_run0 : Option (Grid 12) := box21995_8_gram131_run0Rows.map Grid.ofRows
private theorem box21995_8_gram131_run0_eq : (box21995_8_gram129_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a4a19471948153b7327132a8917491978191b0b460946074ba73857194a16498b385b3908361b260b2b73240b17491b690a690b4609460b31074ba97b8738598b385b3a0b3a0b260b2b73240b1b351b251b05191b0b460)) = box21995_8_gram131_run0 := by decide +kernel

private def box21995_8_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram131_run0.bind (run row21995Orientation.signs 14 0xb1a7a187b7a4a19471948153b7327132a8917491978191b0b4609460))).map Grid.toRows)
private def box21995_8_gram131_run32 : Option (Grid 12) := box21995_8_gram131_run32Rows.map Grid.ofRows
private theorem box21995_8_gram131_run32_eq : (box21995_8_gram131_run0.bind (run row21995Orientation.signs 14 0xb1a7a187b7a4a19471948153b7327132a8917491978191b0b4609460)) = box21995_8_gram131_run32 := by decide +kernel

private theorem box21995_8_gram131_run : box21995_8_gram129_right.bind (run row21995Orientation.signs 46 0xb1a7a187b7a4a19471948153b7327132a8917491978191b0b460946074ba73857194a16498b385b3908361b260b2b73240b17491b690a690b4609460b31074ba97b8738598b385b3a0b3a0b260b2b73240b1b351b251b05191b0b460) = box21995_8_gram131_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xb1a7a187b7a4a19471948153b7327132a8917491978191b0b460946074ba73857194a16498b385b3908361b260b2b73240b17491b690a690b4609460b31074ba97b8738598b385b3a0b3a0b260b2b73240b1b351b251b05191b0b460 box21995_8_gram131_run0_eq (box21995_8_gram131_run32_eq)

def box21995_8_gram131 : Tree 12 := .close 46 0xb1a7a187b7a4a19471948153b7327132a8917491978191b0b460946074ba73857194a16498b385b3908361b260b2b73240b17491b690a690b4609460b31074ba97b8738598b385b3a0b3a0b260b2b73240b1b351b251b05191b0b460
private theorem box21995_8_gram131_checked : box21995_8_gram131.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram129_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram131_run (by decide +kernel)

def box21995_8_gram129 : Tree 12 := .split 23 0x40b1b690b460b720a3b873859083a8b2b6907120321098b382b39083805360b27032b351b251b051325021505310 1 11 (106005587291555) box21995_8_gram130 box21995_8_gram131
private theorem box21995_8_gram129_checked : box21995_8_gram129.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram128_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram129_run box21995_8_gram129_left_eq box21995_8_gram129_right_eq box21995_8_gram130_checked box21995_8_gram131_checked

private def box21995_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram128_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a194a164a891a6909460a164a091409191b0a6909460b720a1b5a164a5b3a2b3a0b3908361b260b2b7327132b690a690a0b9a3b8738598b385b39083b2538053a8b2a0b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram132_run0 : Option (Grid 12) := box21995_8_gram132_run0Rows.map Grid.ofRows
private theorem box21995_8_gram132_run0_eq : (box21995_8_gram128_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a194a164a891a6909460a164a091409191b0a6909460b720a1b5a164a5b3a2b3a0b3908361b260b2b7327132b690a690a0b9a3b8738598b385b39083b2538053a8b2a0b2b351b251b051325021505310)) = box21995_8_gram132_run0 := by decide +kernel

private def box21995_8_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram132_run0.bind (run row21995Orientation.signs 12 0xa271a23171baa3b8a194a164a891a6909460a164a0914091))).map Grid.toRows)
private def box21995_8_gram132_run32 : Option (Grid 12) := box21995_8_gram132_run32Rows.map Grid.ofRows
private theorem box21995_8_gram132_run32_eq : (box21995_8_gram132_run0.bind (run row21995Orientation.signs 12 0xa271a23171baa3b8a194a164a891a6909460a164a0914091)) = box21995_8_gram132_run32 := by decide +kernel

private theorem box21995_8_gram132_run : box21995_8_gram128_right.bind (run row21995Orientation.signs 44 0xa271a23171baa3b8a194a164a891a6909460a164a091409191b0a6909460b720a1b5a164a5b3a2b3a0b3908361b260b2b7327132b690a690a0b9a3b8738598b385b39083b2538053a8b2a0b2b351b251b051325021505310) = box21995_8_gram132_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xa271a23171baa3b8a194a164a891a6909460a164a091409191b0a6909460b720a1b5a164a5b3a2b3a0b3908361b260b2b7327132b690a690a0b9a3b8738598b385b39083b2538053a8b2a0b2b351b251b051325021505310 box21995_8_gram132_run0_eq (box21995_8_gram132_run32_eq)

def box21995_8_gram132 : Tree 12 := .close 44 0xa271a23171baa3b8a194a164a891a6909460a164a091409191b0a6909460b720a1b5a164a5b3a2b3a0b3908361b260b2b7327132b690a690a0b9a3b8738598b385b39083b2538053a8b2a0b2b351b251b051325021505310
private theorem box21995_8_gram132_checked : box21995_8_gram132.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram128_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram132_run (by decide +kernel)

def box21995_8_gram128 : Tree 12 := .split 2 0xb690b051 0 5 (201737715981140) box21995_8_gram129 box21995_8_gram132
private theorem box21995_8_gram128_checked : box21995_8_gram128.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram127_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram128_run box21995_8_gram128_left_eq box21995_8_gram128_right_eq box21995_8_gram129_checked box21995_8_gram132_checked

private def box21995_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram127_right.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_8_gram133_run0 : Option (Grid 12) := box21995_8_gram133_run0Rows.map Grid.ofRows
private theorem box21995_8_gram133_run0_eq : (box21995_8_gram127_right.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_8_gram133_run0 := by decide +kernel

private theorem box21995_8_gram133_run : box21995_8_gram127_right.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_8_gram133_run0 :=
  box21995_8_gram133_run0_eq

private def box21995_8_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram133_run0 0 0 0 5 (201737715981140) false).map Grid.toRows)
private def box21995_8_gram133_left : Option (Grid 12) := box21995_8_gram133_leftRows.map Grid.ofRows
private theorem box21995_8_gram133_left_eq : splitChild? row21995Orientation.signs box21995_8_gram133_run0 0 0 0 5 (201737715981140) false = box21995_8_gram133_left := by decide +kernel

private def box21995_8_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram133_run0 0 0 0 5 (201737715981140) true).map Grid.toRows)
private def box21995_8_gram133_right : Option (Grid 12) := box21995_8_gram133_rightRows.map Grid.ofRows
private theorem box21995_8_gram133_right_eq : splitChild? row21995Orientation.signs box21995_8_gram133_run0 0 0 0 5 (201737715981140) true = box21995_8_gram133_right := by decide +kernel

private def box21995_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram133_left.bind (run row21995Orientation.signs 32 0xb06440b1b47174bab4a771947491b7819781b741b721b460946074ba7194b73240b19781b460946074ba738571947532713240b1b460946074ba97b840b1b690b460b72060b2b73291b0b69071203210738598b385b39083805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram134_run0 : Option (Grid 12) := box21995_8_gram134_run0Rows.map Grid.ofRows
private theorem box21995_8_gram134_run0_eq : (box21995_8_gram133_left.bind (run row21995Orientation.signs 32 0xb06440b1b47174bab4a771947491b7819781b741b721b460946074ba7194b73240b19781b460946074ba738571947532713240b1b460946074ba97b840b1b690b460b72060b2b73291b0b69071203210738598b385b39083805360b27032b351b251b051325021505310)) = box21995_8_gram134_run0 := by decide +kernel

private def box21995_8_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram134_run0.bind (run row21995Orientation.signs 21 0xb06440b1b47174bab4a771947491b7819781b741b721b460946074ba7194b73240b19781b460946074ba))).map Grid.toRows)
private def box21995_8_gram134_run32 : Option (Grid 12) := box21995_8_gram134_run32Rows.map Grid.ofRows
private theorem box21995_8_gram134_run32_eq : (box21995_8_gram134_run0.bind (run row21995Orientation.signs 21 0xb06440b1b47174bab4a771947491b7819781b741b721b460946074ba7194b73240b19781b460946074ba)) = box21995_8_gram134_run32 := by decide +kernel

private theorem box21995_8_gram134_run : box21995_8_gram133_left.bind (run row21995Orientation.signs 53 0xb06440b1b47174bab4a771947491b7819781b741b721b460946074ba7194b73240b19781b460946074ba738571947532713240b1b460946074ba97b840b1b690b460b72060b2b73291b0b69071203210738598b385b39083805360b27032b351b251b051325021505310) = box21995_8_gram134_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0xb06440b1b47174bab4a771947491b7819781b741b721b460946074ba7194b73240b19781b460946074ba738571947532713240b1b460946074ba97b840b1b690b460b72060b2b73291b0b69071203210738598b385b39083805360b27032b351b251b051325021505310 box21995_8_gram134_run0_eq (box21995_8_gram134_run32_eq)

def box21995_8_gram134 : Tree 12 := .close 53 0xb06440b1b47174bab4a771947491b7819781b741b721b460946074ba7194b73240b19781b460946074ba738571947532713240b1b460946074ba97b840b1b690b460b72060b2b73291b0b69071203210738598b385b39083805360b27032b351b251b051325021505310
private theorem box21995_8_gram134_checked : box21995_8_gram134.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram133_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram134_run (by decide +kernel)

private def box21995_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram133_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a187a1947194a164a8917491a6909460b72074baa1b5a164a5b3a2b397839083815361b260b2b7327132409191b0b690a690b4909460a0b9a3b8738598b385b39083b2538053a8b2a0b260b2b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram135_run0 : Option (Grid 12) := box21995_8_gram135_run0Rows.map Grid.ofRows
private theorem box21995_8_gram135_run0_eq : (box21995_8_gram133_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a187a1947194a164a8917491a6909460b72074baa1b5a164a5b3a2b397839083815361b260b2b7327132409191b0b690a690b4909460a0b9a3b8738598b385b39083b2538053a8b2a0b260b2b351b251b051325021505310)) = box21995_8_gram135_run0 := by decide +kernel

private def box21995_8_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram135_run0.bind (run row21995Orientation.signs 16 0xa271a23171baa3b8a187a1947194a164a8917491a6909460b72074baa1b5a164))).map Grid.toRows)
private def box21995_8_gram135_run32 : Option (Grid 12) := box21995_8_gram135_run32Rows.map Grid.ofRows
private theorem box21995_8_gram135_run32_eq : (box21995_8_gram135_run0.bind (run row21995Orientation.signs 16 0xa271a23171baa3b8a187a1947194a164a8917491a6909460b72074baa1b5a164)) = box21995_8_gram135_run32 := by decide +kernel

private theorem box21995_8_gram135_run : box21995_8_gram133_right.bind (run row21995Orientation.signs 48 0xa271a23171baa3b8a187a1947194a164a8917491a6909460b72074baa1b5a164a5b3a2b397839083815361b260b2b7327132409191b0b690a690b4909460a0b9a3b8738598b385b39083b2538053a8b2a0b260b2b351b251b051325021505310) = box21995_8_gram135_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xa271a23171baa3b8a187a1947194a164a8917491a6909460b72074baa1b5a164a5b3a2b397839083815361b260b2b7327132409191b0b690a690b4909460a0b9a3b8738598b385b39083b2538053a8b2a0b260b2b351b251b051325021505310 box21995_8_gram135_run0_eq (box21995_8_gram135_run32_eq)

def box21995_8_gram135 : Tree 12 := .close 48 0xa271a23171baa3b8a187a1947194a164a8917491a6909460b72074baa1b5a164a5b3a2b397839083815361b260b2b7327132409191b0b690a690b4909460a0b9a3b8738598b385b39083b2538053a8b2a0b260b2b351b251b051325021505310
private theorem box21995_8_gram135_checked : box21995_8_gram135.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram133_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram135_run (by decide +kernel)

def box21995_8_gram133 : Tree 12 := .split 2 0xb690b051 0 5 (201737715981140) box21995_8_gram134 box21995_8_gram135
private theorem box21995_8_gram133_checked : box21995_8_gram133.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram127_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram133_run box21995_8_gram133_left_eq box21995_8_gram133_right_eq box21995_8_gram134_checked box21995_8_gram135_checked

def box21995_8_gram127 : Tree 12 := .split 4 0x7385908380535310 1 11 (108894364977537) box21995_8_gram128 box21995_8_gram133
private theorem box21995_8_gram127_checked : box21995_8_gram127.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram117_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram127_run box21995_8_gram127_left_eq box21995_8_gram127_right_eq box21995_8_gram128_checked box21995_8_gram133_checked

def box21995_8_gram117 : Tree 12 := .split 1 0x98b1 0 5 (196362625661373) box21995_8_gram118 box21995_8_gram127
theorem box21995_8_gram117_checked : box21995_8_gram117.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram101_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram117_run box21995_8_gram117_left_eq box21995_8_gram117_right_eq box21995_8_gram118_checked box21995_8_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
