module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram134_right.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_11_gram142_run0 : Option (Grid 12) := box21995_11_gram142_run0Rows.map Grid.ofRows
private theorem box21995_11_gram142_run0_eq : (box21995_11_gram134_right.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_11_gram142_run0 := by decide +kernel

private theorem box21995_11_gram142_run : box21995_11_gram134_right.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_11_gram142_run0 :=
  box21995_11_gram142_run0_eq

private def box21995_11_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram142_run0 0 0 0 5 (181366732883508) false).map Grid.toRows)
private def box21995_11_gram142_left : Option (Grid 12) := box21995_11_gram142_leftRows.map Grid.ofRows
private theorem box21995_11_gram142_left_eq : splitChild? row21995Orientation.signs box21995_11_gram142_run0 0 0 0 5 (181366732883508) false = box21995_11_gram142_left := by decide +kernel

private def box21995_11_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram142_run0 0 0 0 5 (181366732883508) true).map Grid.toRows)
private def box21995_11_gram142_right : Option (Grid 12) := box21995_11_gram142_rightRows.map Grid.ofRows
private theorem box21995_11_gram142_right_eq : splitChild? row21995Orientation.signs box21995_11_gram142_run0 0 0 0 5 (181366732883508) true = box21995_11_gram142_right := by decide +kernel

private def box21995_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram142_left.bind (run row21995Orientation.signs 32 0x73857532738575327385753273857532b690738560b27532b690738560b275327132b690738560b270527532b690738560b27532b690738560b282b375327032b690b72071203210738580537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram143_run0 : Option (Grid 12) := box21995_11_gram143_run0Rows.map Grid.ofRows
private theorem box21995_11_gram143_run0_eq : (box21995_11_gram142_left.bind (run row21995Orientation.signs 32 0x73857532738575327385753273857532b690738560b27532b690738560b275327132b690738560b270527532b690738560b27532b690738560b282b375327032b690b72071203210738580537032b351b251b051325021505310)) = box21995_11_gram143_run0 := by decide +kernel

private def box21995_11_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram143_run0.bind (run row21995Orientation.signs 13 0x73857532738575327385753273857532b690738560b27532b690))).map Grid.toRows)
private def box21995_11_gram143_run32 : Option (Grid 12) := box21995_11_gram143_run32Rows.map Grid.ofRows
private theorem box21995_11_gram143_run32_eq : (box21995_11_gram143_run0.bind (run row21995Orientation.signs 13 0x73857532738575327385753273857532b690738560b27532b690)) = box21995_11_gram143_run32 := by decide +kernel

private theorem box21995_11_gram143_run : box21995_11_gram142_left.bind (run row21995Orientation.signs 45 0x73857532738575327385753273857532b690738560b27532b690738560b275327132b690738560b270527532b690738560b27532b690738560b282b375327032b690b72071203210738580537032b351b251b051325021505310) = box21995_11_gram143_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0x73857532738575327385753273857532b690738560b27532b690738560b275327132b690738560b270527532b690738560b27532b690738560b282b375327032b690b72071203210738580537032b351b251b051325021505310 box21995_11_gram143_run0_eq (box21995_11_gram143_run32_eq)

private def box21995_11_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram143_run32 0 0 1 11 (112253881248376) false).map Grid.toRows)
private def box21995_11_gram143_left : Option (Grid 12) := box21995_11_gram143_leftRows.map Grid.ofRows
private theorem box21995_11_gram143_left_eq : splitChild? row21995Orientation.signs box21995_11_gram143_run32 0 0 1 11 (112253881248376) false = box21995_11_gram143_left := by decide +kernel

private def box21995_11_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram143_run32 0 0 1 11 (112253881248376) true).map Grid.toRows)
private def box21995_11_gram143_right : Option (Grid 12) := box21995_11_gram143_rightRows.map Grid.ofRows
private theorem box21995_11_gram143_right_eq : splitChild? row21995Orientation.signs box21995_11_gram143_run32 0 0 1 11 (112253881248376) true = box21995_11_gram143_right := by decide +kernel

private def box21995_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram143_left.bind (run row21995Orientation.signs 32 0x7321731071ba73b8a197b7a471a4a16461b2704274b142b140b1b781b471b7419741a6b0b4a0b690b460946074ba97b8a197a0977194b732a091b781947197414031b460946074ba71ba97b873854375a16460b2b732753254714351a6b0b690b46074baa087738598b385b380b3a8b261b260b2b732753254b191b0b690b460b310738585b382b3a0b260b2b781b351b251b051))).map Grid.toRows)
private def box21995_11_gram144_run0 : Option (Grid 12) := box21995_11_gram144_run0Rows.map Grid.ofRows
private theorem box21995_11_gram144_run0_eq : (box21995_11_gram143_left.bind (run row21995Orientation.signs 32 0x7321731071ba73b8a197b7a471a4a16461b2704274b142b140b1b781b471b7419741a6b0b4a0b690b460946074ba97b8a197a0977194b732a091b781947197414031b460946074ba71ba97b873854375a16460b2b732753254714351a6b0b690b46074baa087738598b385b380b3a8b261b260b2b732753254b191b0b690b460b310738585b382b3a0b260b2b781b351b251b051)) = box21995_11_gram144_run0 := by decide +kernel

private def box21995_11_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram144_run0.bind (run row21995Orientation.signs 32 0x7321731071ba73b8a197b7a471a4a16461b2704274b142b140b1b781b471b7419741a6b0b4a0b690b460946074ba97b8a197a0977194b732a091b781947197414031b460946074ba71ba97b873854375a16460b2))).map Grid.toRows)
private def box21995_11_gram144_run32 : Option (Grid 12) := box21995_11_gram144_run32Rows.map Grid.ofRows
private theorem box21995_11_gram144_run32_eq : (box21995_11_gram144_run0.bind (run row21995Orientation.signs 32 0x7321731071ba73b8a197b7a471a4a16461b2704274b142b140b1b781b471b7419741a6b0b4a0b690b460946074ba97b8a197a0977194b732a091b781947197414031b460946074ba71ba97b873854375a16460b2)) = box21995_11_gram144_run32 := by decide +kernel

private def box21995_11_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram144_run32.bind (run row21995Orientation.signs 10 0x7321731071ba73b8a197b7a471a4a16461b27042))).map Grid.toRows)
private def box21995_11_gram144_run64 : Option (Grid 12) := box21995_11_gram144_run64Rows.map Grid.ofRows
private theorem box21995_11_gram144_run64_eq : (box21995_11_gram144_run32.bind (run row21995Orientation.signs 10 0x7321731071ba73b8a197b7a471a4a16461b27042)) = box21995_11_gram144_run64 := by decide +kernel

private theorem box21995_11_gram144_run : box21995_11_gram143_left.bind (run row21995Orientation.signs 74 0x7321731071ba73b8a197b7a471a4a16461b2704274b142b140b1b781b471b7419741a6b0b4a0b690b460946074ba97b8a197a0977194b732a091b781947197414031b460946074ba71ba97b873854375a16460b2b732753254714351a6b0b690b46074baa087738598b385b380b3a8b261b260b2b732753254b191b0b690b460b310738585b382b3a0b260b2b781b351b251b051) = box21995_11_gram144_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0x7321731071ba73b8a197b7a471a4a16461b2704274b142b140b1b781b471b7419741a6b0b4a0b690b460946074ba97b8a197a0977194b732a091b781947197414031b460946074ba71ba97b873854375a16460b2b732753254714351a6b0b690b46074baa087738598b385b380b3a8b261b260b2b732753254b191b0b690b460b310738585b382b3a0b260b2b781b351b251b051 box21995_11_gram144_run0_eq (run_from_eq row21995Orientation.signs 32 10 0x7321731071ba73b8a197b7a471a4a16461b2704274b142b140b1b781b471b7419741a6b0b4a0b690b460946074ba97b8a197a0977194b732a091b781947197414031b460946074ba71ba97b873854375a16460b2 box21995_11_gram144_run32_eq (box21995_11_gram144_run64_eq))

def box21995_11_gram144 : Tree 12 := .close 74 0x7321731071ba73b8a197b7a471a4a16461b2704274b142b140b1b781b471b7419741a6b0b4a0b690b460946074ba97b8a197a0977194b732a091b781947197414031b460946074ba71ba97b873854375a16460b2b732753254714351a6b0b690b46074baa087738598b385b380b3a8b261b260b2b732753254b191b0b690b460b310738585b382b3a0b260b2b781b351b251b051
private theorem box21995_11_gram144_checked : box21995_11_gram144.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram143_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram144_run (by decide +kernel)

private def box21995_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram143_right.bind (run row21995Orientation.signs 32 0x98719761764174ba71ba97b8a197b7a471a46174a16461b276527642753274b142b1b781b471b7419741a6b091b0b4a0b690b460946074ba97b8a197a09773857194908365b260b2b73275327491a0919471974191b0b690b4609460813074ba97b87385a16498b385b380b3908361b260b2b7327532a6b0b690b460b720b310a087738598b385b380b3a8b2a0b260b27532b351b251b051))).map Grid.toRows)
private def box21995_11_gram145_run0 : Option (Grid 12) := box21995_11_gram145_run0Rows.map Grid.ofRows
private theorem box21995_11_gram145_run0_eq : (box21995_11_gram143_right.bind (run row21995Orientation.signs 32 0x98719761764174ba71ba97b8a197b7a471a46174a16461b276527642753274b142b1b781b471b7419741a6b091b0b4a0b690b460946074ba97b8a197a09773857194908365b260b2b73275327491a0919471974191b0b690b4609460813074ba97b87385a16498b385b380b3908361b260b2b7327532a6b0b690b460b720b310a087738598b385b380b3a8b2a0b260b27532b351b251b051)) = box21995_11_gram145_run0 := by decide +kernel

private def box21995_11_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram145_run0.bind (run row21995Orientation.signs 32 0x98719761764174ba71ba97b8a197b7a471a46174a16461b276527642753274b142b1b781b471b7419741a6b091b0b4a0b690b460946074ba97b8a197a09773857194908365b260b2b73275327491a0919471974191b0b690))).map Grid.toRows)
private def box21995_11_gram145_run32 : Option (Grid 12) := box21995_11_gram145_run32Rows.map Grid.ofRows
private theorem box21995_11_gram145_run32_eq : (box21995_11_gram145_run0.bind (run row21995Orientation.signs 32 0x98719761764174ba71ba97b8a197b7a471a46174a16461b276527642753274b142b1b781b471b7419741a6b091b0b4a0b690b460946074ba97b8a197a09773857194908365b260b2b73275327491a0919471974191b0b690)) = box21995_11_gram145_run32 := by decide +kernel

private def box21995_11_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram145_run32.bind (run row21995Orientation.signs 12 0x98719761764174ba71ba97b8a197b7a471a46174a16461b2))).map Grid.toRows)
private def box21995_11_gram145_run64 : Option (Grid 12) := box21995_11_gram145_run64Rows.map Grid.ofRows
private theorem box21995_11_gram145_run64_eq : (box21995_11_gram145_run32.bind (run row21995Orientation.signs 12 0x98719761764174ba71ba97b8a197b7a471a46174a16461b2)) = box21995_11_gram145_run64 := by decide +kernel

private theorem box21995_11_gram145_run : box21995_11_gram143_right.bind (run row21995Orientation.signs 76 0x98719761764174ba71ba97b8a197b7a471a46174a16461b276527642753274b142b1b781b471b7419741a6b091b0b4a0b690b460946074ba97b8a197a09773857194908365b260b2b73275327491a0919471974191b0b690b4609460813074ba97b87385a16498b385b380b3908361b260b2b7327532a6b0b690b460b720b310a087738598b385b380b3a8b2a0b260b27532b351b251b051) = box21995_11_gram145_run64 :=
  run_from_eq row21995Orientation.signs 32 44 0x98719761764174ba71ba97b8a197b7a471a46174a16461b276527642753274b142b1b781b471b7419741a6b091b0b4a0b690b460946074ba97b8a197a09773857194908365b260b2b73275327491a0919471974191b0b690b4609460813074ba97b87385a16498b385b380b3908361b260b2b7327532a6b0b690b460b720b310a087738598b385b380b3a8b2a0b260b27532b351b251b051 box21995_11_gram145_run0_eq (run_from_eq row21995Orientation.signs 32 12 0x98719761764174ba71ba97b8a197b7a471a46174a16461b276527642753274b142b1b781b471b7419741a6b091b0b4a0b690b460946074ba97b8a197a09773857194908365b260b2b73275327491a0919471974191b0b690 box21995_11_gram145_run32_eq (box21995_11_gram145_run64_eq))

def box21995_11_gram145 : Tree 12 := .close 76 0x98719761764174ba71ba97b8a197b7a471a46174a16461b276527642753274b142b1b781b471b7419741a6b091b0b4a0b690b460946074ba97b8a197a09773857194908365b260b2b73275327491a0919471974191b0b690b4609460813074ba97b87385a16498b385b380b3908361b260b2b7327532a6b0b690b460b720b310a087738598b385b380b3a8b2a0b260b27532b351b251b051
private theorem box21995_11_gram145_checked : box21995_11_gram145.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram143_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram145_run (by decide +kernel)

def box21995_11_gram143 : Tree 12 := .split 45 0x73857532738575327385753273857532b690738560b27532b690738560b275327132b690738560b270527532b690738560b27532b690738560b282b375327032b690b72071203210738580537032b351b251b051325021505310 1 11 (112253881248376) box21995_11_gram144 box21995_11_gram145
private theorem box21995_11_gram143_checked : box21995_11_gram143.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram142_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram143_run box21995_11_gram143_left_eq box21995_11_gram143_right_eq box21995_11_gram144_checked box21995_11_gram145_checked

private def box21995_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram142_right.bind (run row21995Orientation.signs 22 0x70527532b690738582b360b2753271327032b690712032107385908380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram146_run0 : Option (Grid 12) := box21995_11_gram146_run0Rows.map Grid.ofRows
private theorem box21995_11_gram146_run0_eq : (box21995_11_gram142_right.bind (run row21995Orientation.signs 22 0x70527532b690738582b360b2753271327032b690712032107385908380537032b351b251b051325021505310)) = box21995_11_gram146_run0 := by decide +kernel

private theorem box21995_11_gram146_run : box21995_11_gram142_right.bind (run row21995Orientation.signs 22 0x70527532b690738582b360b2753271327032b690712032107385908380537032b351b251b051325021505310) = box21995_11_gram146_run0 :=
  box21995_11_gram146_run0_eq

private def box21995_11_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram146_run0 0 0 1 11 (112253881248376) false).map Grid.toRows)
private def box21995_11_gram146_left : Option (Grid 12) := box21995_11_gram146_leftRows.map Grid.ofRows
private theorem box21995_11_gram146_left_eq : splitChild? row21995Orientation.signs box21995_11_gram146_run0 0 0 1 11 (112253881248376) false = box21995_11_gram146_left := by decide +kernel

private def box21995_11_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram146_run0 0 0 1 11 (112253881248376) true).map Grid.toRows)
private def box21995_11_gram146_right : Option (Grid 12) := box21995_11_gram146_rightRows.map Grid.ofRows
private theorem box21995_11_gram146_right_eq : splitChild? row21995Orientation.signs box21995_11_gram146_run0 0 0 1 11 (112253881248376) true = box21995_11_gram146_right := by decide +kernel

private def box21995_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram146_left.bind (run row21995Orientation.signs 32 0xb1a7b7a471a4a16461b274b1b471b741a6b0a1b0b4a0b46074baa097a0b1a091b78197414031b460946074ba71ba97b8a1974375a164b732753240b154714351a6b0b690b46074ba97b8a0877385a8b261b260b2b732753254b140b17491a091b690b4607385a16498b385b382b380b361b260b270527532a6b091b0b6909460b720b31097b8a087738585b380b3a8b2a0b260b2b732b351b251b051))).map Grid.toRows)
private def box21995_11_gram147_run0 : Option (Grid 12) := box21995_11_gram147_run0Rows.map Grid.ofRows
private theorem box21995_11_gram147_run0_eq : (box21995_11_gram146_left.bind (run row21995Orientation.signs 32 0xb1a7b7a471a4a16461b274b1b471b741a6b0a1b0b4a0b46074baa097a0b1a091b78197414031b460946074ba71ba97b8a1974375a164b732753240b154714351a6b0b690b46074ba97b8a0877385a8b261b260b2b732753254b140b17491a091b690b4607385a16498b385b382b380b361b260b270527532a6b091b0b6909460b720b31097b8a087738585b380b3a8b2a0b260b2b732b351b251b051)) = box21995_11_gram147_run0 := by decide +kernel

private def box21995_11_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram147_run0.bind (run row21995Orientation.signs 32 0xb1a7b7a471a4a16461b274b1b471b741a6b0a1b0b4a0b46074baa097a0b1a091b78197414031b460946074ba71ba97b8a1974375a164b732753240b154714351a6b0b690b46074ba97b8a0877385a8b261b260b2b732753254b140b1))).map Grid.toRows)
private def box21995_11_gram147_run32 : Option (Grid 12) := box21995_11_gram147_run32Rows.map Grid.ofRows
private theorem box21995_11_gram147_run32_eq : (box21995_11_gram147_run0.bind (run row21995Orientation.signs 32 0xb1a7b7a471a4a16461b274b1b471b741a6b0a1b0b4a0b46074baa097a0b1a091b78197414031b460946074ba71ba97b8a1974375a164b732753240b154714351a6b0b690b46074ba97b8a0877385a8b261b260b2b732753254b140b1)) = box21995_11_gram147_run32 := by decide +kernel

private def box21995_11_gram147_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram147_run32.bind (run row21995Orientation.signs 14 0xb1a7b7a471a4a16461b274b1b471b741a6b0a1b0b4a0b46074baa097))).map Grid.toRows)
private def box21995_11_gram147_run64 : Option (Grid 12) := box21995_11_gram147_run64Rows.map Grid.ofRows
private theorem box21995_11_gram147_run64_eq : (box21995_11_gram147_run32.bind (run row21995Orientation.signs 14 0xb1a7b7a471a4a16461b274b1b471b741a6b0a1b0b4a0b46074baa097)) = box21995_11_gram147_run64 := by decide +kernel

private theorem box21995_11_gram147_run : box21995_11_gram146_left.bind (run row21995Orientation.signs 78 0xb1a7b7a471a4a16461b274b1b471b741a6b0a1b0b4a0b46074baa097a0b1a091b78197414031b460946074ba71ba97b8a1974375a164b732753240b154714351a6b0b690b46074ba97b8a0877385a8b261b260b2b732753254b140b17491a091b690b4607385a16498b385b382b380b361b260b270527532a6b091b0b6909460b720b31097b8a087738585b380b3a8b2a0b260b2b732b351b251b051) = box21995_11_gram147_run64 :=
  run_from_eq row21995Orientation.signs 32 46 0xb1a7b7a471a4a16461b274b1b471b741a6b0a1b0b4a0b46074baa097a0b1a091b78197414031b460946074ba71ba97b8a1974375a164b732753240b154714351a6b0b690b46074ba97b8a0877385a8b261b260b2b732753254b140b17491a091b690b4607385a16498b385b382b380b361b260b270527532a6b091b0b6909460b720b31097b8a087738585b380b3a8b2a0b260b2b732b351b251b051 box21995_11_gram147_run0_eq (run_from_eq row21995Orientation.signs 32 14 0xb1a7b7a471a4a16461b274b1b471b741a6b0a1b0b4a0b46074baa097a0b1a091b78197414031b460946074ba71ba97b8a1974375a164b732753240b154714351a6b0b690b46074ba97b8a0877385a8b261b260b2b732753254b140b1 box21995_11_gram147_run32_eq (box21995_11_gram147_run64_eq))

def box21995_11_gram147 : Tree 12 := .close 78 0xb1a7b7a471a4a16461b274b1b471b741a6b0a1b0b4a0b46074baa097a0b1a091b78197414031b460946074ba71ba97b8a1974375a164b732753240b154714351a6b0b690b46074ba97b8a0877385a8b261b260b2b732753254b140b17491a091b690b4607385a16498b385b382b380b361b260b270527532a6b091b0b6909460b720b31097b8a087738585b380b3a8b2a0b260b2b732b351b251b051
private theorem box21995_11_gram147_checked : box21995_11_gram147.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram146_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram147_run (by decide +kernel)

private def box21995_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram146_right.bind (run row21995Orientation.signs 32 0xb1a7a19771a4a1647491b7819781b7419741a6b0a1b0b4a0b690b460946074baa197a097719461b260b2b73240b1a091974191b0b690b460946074ba97b87385a164908361b260b2b732753240b1a6b0b690b460a087738598b385b380b3a8b260b27532b690b720b310738585b382b3a0b260b2b351b251b051))).map Grid.toRows)
private def box21995_11_gram148_run0 : Option (Grid 12) := box21995_11_gram148_run0Rows.map Grid.ofRows
private theorem box21995_11_gram148_run0_eq : (box21995_11_gram146_right.bind (run row21995Orientation.signs 32 0xb1a7a19771a4a1647491b7819781b7419741a6b0a1b0b4a0b690b460946074baa197a097719461b260b2b73240b1a091974191b0b690b460946074ba97b87385a164908361b260b2b732753240b1a6b0b690b460a087738598b385b380b3a8b260b27532b690b720b310738585b382b3a0b260b2b351b251b051)) = box21995_11_gram148_run0 := by decide +kernel

private def box21995_11_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram148_run0.bind (run row21995Orientation.signs 29 0xb1a7a19771a4a1647491b7819781b7419741a6b0a1b0b4a0b690b460946074baa197a097719461b260b2b73240b1a091974191b0b690b4609460))).map Grid.toRows)
private def box21995_11_gram148_run32 : Option (Grid 12) := box21995_11_gram148_run32Rows.map Grid.ofRows
private theorem box21995_11_gram148_run32_eq : (box21995_11_gram148_run0.bind (run row21995Orientation.signs 29 0xb1a7a19771a4a1647491b7819781b7419741a6b0a1b0b4a0b690b460946074baa197a097719461b260b2b73240b1a091974191b0b690b4609460)) = box21995_11_gram148_run32 := by decide +kernel

private theorem box21995_11_gram148_run : box21995_11_gram146_right.bind (run row21995Orientation.signs 61 0xb1a7a19771a4a1647491b7819781b7419741a6b0a1b0b4a0b690b460946074baa197a097719461b260b2b73240b1a091974191b0b690b460946074ba97b87385a164908361b260b2b732753240b1a6b0b690b460a087738598b385b380b3a8b260b27532b690b720b310738585b382b3a0b260b2b351b251b051) = box21995_11_gram148_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0xb1a7a19771a4a1647491b7819781b7419741a6b0a1b0b4a0b690b460946074baa197a097719461b260b2b73240b1a091974191b0b690b460946074ba97b87385a164908361b260b2b732753240b1a6b0b690b460a087738598b385b380b3a8b260b27532b690b720b310738585b382b3a0b260b2b351b251b051 box21995_11_gram148_run0_eq (box21995_11_gram148_run32_eq)

def box21995_11_gram148 : Tree 12 := .close 61 0xb1a7a19771a4a1647491b7819781b7419741a6b0a1b0b4a0b690b460946074baa197a097719461b260b2b73240b1a091974191b0b690b460946074ba97b87385a164908361b260b2b732753240b1a6b0b690b460a087738598b385b380b3a8b260b27532b690b720b310738585b382b3a0b260b2b351b251b051
private theorem box21995_11_gram148_checked : box21995_11_gram148.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram146_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram148_run (by decide +kernel)

def box21995_11_gram146 : Tree 12 := .split 22 0x70527532b690738582b360b2753271327032b690712032107385908380537032b351b251b051325021505310 1 11 (112253881248376) box21995_11_gram147 box21995_11_gram148
private theorem box21995_11_gram146_checked : box21995_11_gram146.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram142_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram146_run box21995_11_gram146_left_eq box21995_11_gram146_right_eq box21995_11_gram147_checked box21995_11_gram148_checked

def box21995_11_gram142 : Tree 12 := .split 3 0x98b3b310b051 0 5 (181366732883508) box21995_11_gram143 box21995_11_gram146
theorem box21995_11_gram142_checked : box21995_11_gram142.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram134_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram142_run box21995_11_gram142_left_eq box21995_11_gram142_right_eq box21995_11_gram143_checked box21995_11_gram146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
