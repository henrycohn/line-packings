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
private theorem box21995_9_gram136_run : box21995_9_gram135_left.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram135_left :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram135_left

private def box21995_9_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram135_left 0 0 1 11 (109150172965075) false).map Grid.toRows)
private def box21995_9_gram136_left : Option (Grid 12) := box21995_9_gram136_leftRows.map Grid.ofRows
private theorem box21995_9_gram136_left_eq : splitChild? row21995Orientation.signs box21995_9_gram135_left 0 0 1 11 (109150172965075) false = box21995_9_gram136_left := by decide +kernel

private def box21995_9_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram135_left 0 0 1 11 (109150172965075) true).map Grid.toRows)
private def box21995_9_gram136_right : Option (Grid 12) := box21995_9_gram136_rightRows.map Grid.ofRows
private theorem box21995_9_gram136_right_eq : splitChild? row21995Orientation.signs box21995_9_gram135_left 0 0 1 11 (109150172965075) true = box21995_9_gram136_right := by decide +kernel

private def box21995_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram136_left.bind (run row21995Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box21995_9_gram137_run0 : Option (Grid 12) := box21995_9_gram137_run0Rows.map Grid.ofRows
private theorem box21995_9_gram137_run0_eq : (box21995_9_gram136_left.bind (run row21995Orientation.signs 1 0x85b1)) = box21995_9_gram137_run0 := by decide +kernel

private theorem box21995_9_gram137_run : box21995_9_gram136_left.bind (run row21995Orientation.signs 1 0x85b1) = box21995_9_gram137_run0 :=
  box21995_9_gram137_run0_eq

private def box21995_9_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram137_run0 0 0 0 5 (191362525401392) false).map Grid.toRows)
private def box21995_9_gram137_left : Option (Grid 12) := box21995_9_gram137_leftRows.map Grid.ofRows
private theorem box21995_9_gram137_left_eq : splitChild? row21995Orientation.signs box21995_9_gram137_run0 0 0 0 5 (191362525401392) false = box21995_9_gram137_left := by decide +kernel

private def box21995_9_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram137_run0 0 0 0 5 (191362525401392) true).map Grid.toRows)
private def box21995_9_gram137_right : Option (Grid 12) := box21995_9_gram137_rightRows.map Grid.ofRows
private theorem box21995_9_gram137_right_eq : splitChild? row21995Orientation.signs box21995_9_gram137_run0 0 0 0 5 (191362525401392) true = box21995_9_gram137_right := by decide +kernel

private def box21995_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram137_left.bind (run row21995Orientation.signs 32 0x84a77385753274ba7385b7327532738575327385753273857052753274b1b46073857532b690738560b271327032b690b7207120321082b390838053a8b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram138_run0 : Option (Grid 12) := box21995_9_gram138_run0Rows.map Grid.ofRows
private theorem box21995_9_gram138_run0_eq : (box21995_9_gram137_left.bind (run row21995Orientation.signs 32 0x84a77385753274ba7385b7327532738575327385753273857052753274b1b46073857532b690738560b271327032b690b7207120321082b390838053a8b27032b351b251b051325021505310)) = box21995_9_gram138_run0 := by decide +kernel

private def box21995_9_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram138_run0.bind (run row21995Orientation.signs 6 0x84a77385753274ba7385b732))).map Grid.toRows)
private def box21995_9_gram138_run32 : Option (Grid 12) := box21995_9_gram138_run32Rows.map Grid.ofRows
private theorem box21995_9_gram138_run32_eq : (box21995_9_gram138_run0.bind (run row21995Orientation.signs 6 0x84a77385753274ba7385b732)) = box21995_9_gram138_run32 := by decide +kernel

private theorem box21995_9_gram138_run : box21995_9_gram137_left.bind (run row21995Orientation.signs 38 0x84a77385753274ba7385b7327532738575327385753273857052753274b1b46073857532b690738560b271327032b690b7207120321082b390838053a8b27032b351b251b051325021505310) = box21995_9_gram138_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x84a77385753274ba7385b7327532738575327385753273857052753274b1b46073857532b690738560b271327032b690b7207120321082b390838053a8b27032b351b251b051325021505310 box21995_9_gram138_run0_eq (box21995_9_gram138_run32_eq)

private def box21995_9_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram138_run32 0 0 1 11 (106289080761636) false).map Grid.toRows)
private def box21995_9_gram138_left : Option (Grid 12) := box21995_9_gram138_leftRows.map Grid.ofRows
private theorem box21995_9_gram138_left_eq : splitChild? row21995Orientation.signs box21995_9_gram138_run32 0 0 1 11 (106289080761636) false = box21995_9_gram138_left := by decide +kernel

private def box21995_9_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram138_run32 0 0 1 11 (106289080761636) true).map Grid.toRows)
private def box21995_9_gram138_right : Option (Grid 12) := box21995_9_gram138_rightRows.map Grid.ofRows
private theorem box21995_9_gram138_right_eq : splitChild? row21995Orientation.signs box21995_9_gram138_run32 0 0 1 11 (106289080761636) true = box21995_9_gram138_right := by decide +kernel

private def box21995_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram138_left.bind (run row21995Orientation.signs 32 0xb06460727642704242b140b1769197819871b471b7419741972191b061b0b4a0b690b460946074ba71ba97b8a087a1649283908361b260b2b732a8917491a091b781a6b091b0b690b4609460813071ba97b8a0877385a16498b385b380b39083a8b261b260b2b732753240b1a6b0b690b460b310a087738598b382b380b3a8b2a0b260b2753285b140b1b351b251b051))).map Grid.toRows)
private def box21995_9_gram139_run0 : Option (Grid 12) := box21995_9_gram139_run0Rows.map Grid.ofRows
private theorem box21995_9_gram139_run0_eq : (box21995_9_gram138_left.bind (run row21995Orientation.signs 32 0xb06460727642704242b140b1769197819871b471b7419741972191b061b0b4a0b690b460946074ba71ba97b8a087a1649283908361b260b2b732a8917491a091b781a6b091b0b690b4609460813071ba97b8a0877385a16498b385b380b39083a8b261b260b2b732753240b1a6b0b690b460b310a087738598b382b380b3a8b2a0b260b2753285b140b1b351b251b051)) = box21995_9_gram139_run0 := by decide +kernel

private def box21995_9_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram139_run0.bind (run row21995Orientation.signs 32 0xb06460727642704242b140b1769197819871b471b7419741972191b061b0b4a0b690b460946074ba71ba97b8a087a1649283908361b260b2b732a8917491a091b781a6b091b0b690b4609460813071ba))).map Grid.toRows)
private def box21995_9_gram139_run32 : Option (Grid 12) := box21995_9_gram139_run32Rows.map Grid.ofRows
private theorem box21995_9_gram139_run32_eq : (box21995_9_gram139_run0.bind (run row21995Orientation.signs 32 0xb06460727642704242b140b1769197819871b471b7419741972191b061b0b4a0b690b460946074ba71ba97b8a087a1649283908361b260b2b732a8917491a091b781a6b091b0b690b4609460813071ba)) = box21995_9_gram139_run32 := by decide +kernel

private def box21995_9_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram139_run32.bind (run row21995Orientation.signs 8 0xb06460727642704242b140b176919781))).map Grid.toRows)
private def box21995_9_gram139_run64 : Option (Grid 12) := box21995_9_gram139_run64Rows.map Grid.ofRows
private theorem box21995_9_gram139_run64_eq : (box21995_9_gram139_run32.bind (run row21995Orientation.signs 8 0xb06460727642704242b140b176919781)) = box21995_9_gram139_run64 := by decide +kernel

private theorem box21995_9_gram139_run : box21995_9_gram138_left.bind (run row21995Orientation.signs 72 0xb06460727642704242b140b1769197819871b471b7419741972191b061b0b4a0b690b460946074ba71ba97b8a087a1649283908361b260b2b732a8917491a091b781a6b091b0b690b4609460813071ba97b8a0877385a16498b385b380b39083a8b261b260b2b732753240b1a6b0b690b460b310a087738598b382b380b3a8b2a0b260b2753285b140b1b351b251b051) = box21995_9_gram139_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0xb06460727642704242b140b1769197819871b471b7419741972191b061b0b4a0b690b460946074ba71ba97b8a087a1649283908361b260b2b732a8917491a091b781a6b091b0b690b4609460813071ba97b8a0877385a16498b385b380b39083a8b261b260b2b732753240b1a6b0b690b460b310a087738598b382b380b3a8b2a0b260b2753285b140b1b351b251b051 box21995_9_gram139_run0_eq (run_from_eq row21995Orientation.signs 32 8 0xb06460727642704242b140b1769197819871b471b7419741972191b061b0b4a0b690b460946074ba71ba97b8a087a1649283908361b260b2b732a8917491a091b781a6b091b0b690b4609460813071ba box21995_9_gram139_run32_eq (box21995_9_gram139_run64_eq))

def box21995_9_gram139 : Tree 12 := .close 72 0xb06460727642704242b140b1769197819871b471b7419741972191b061b0b4a0b690b460946074ba71ba97b8a087a1649283908361b260b2b732a8917491a091b781a6b091b0b690b4609460813071ba97b8a0877385a16498b385b380b39083a8b261b260b2b732753240b1a6b0b690b460b310a087738598b382b380b3a8b2a0b260b2753285b140b1b351b251b051
private theorem box21995_9_gram139_checked : box21995_9_gram139.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram138_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram139_run (by decide +kernel)

private def box21995_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram138_right.bind (run row21995Orientation.signs 32 0x974194b091b0b4a0946074ba71ba97b8a087a164a854a5b39083845361b260b24372a5b174b154b140b1b781547143517051b741a6b0b690b46074ba71baa3b8a08773858475a16498b385b380b39083a8b261b260b2b732753254b142b140b1a6b0b690b460b31074baa087738598b385b382b380b3a8b2a0b260b2b732753240b1b351b251b051))).map Grid.toRows)
private def box21995_9_gram140_run0 : Option (Grid 12) := box21995_9_gram140_run0Rows.map Grid.ofRows
private theorem box21995_9_gram140_run0_eq : (box21995_9_gram138_right.bind (run row21995Orientation.signs 32 0x974194b091b0b4a0946074ba71ba97b8a087a164a854a5b39083845361b260b24372a5b174b154b140b1b781547143517051b741a6b0b690b46074ba71baa3b8a08773858475a16498b385b380b39083a8b261b260b2b732753254b142b140b1a6b0b690b460b31074baa087738598b385b382b380b3a8b2a0b260b2b732753240b1b351b251b051)) = box21995_9_gram140_run0 := by decide +kernel

private def box21995_9_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram140_run0.bind (run row21995Orientation.signs 32 0x974194b091b0b4a0946074ba71ba97b8a087a164a854a5b39083845361b260b24372a5b174b154b140b1b781547143517051b741a6b0b690b46074ba71baa3b8a08773858475a164))).map Grid.toRows)
private def box21995_9_gram140_run32 : Option (Grid 12) := box21995_9_gram140_run32Rows.map Grid.ofRows
private theorem box21995_9_gram140_run32_eq : (box21995_9_gram140_run0.bind (run row21995Orientation.signs 32 0x974194b091b0b4a0946074ba71ba97b8a087a164a854a5b39083845361b260b24372a5b174b154b140b1b781547143517051b741a6b0b690b46074ba71baa3b8a08773858475a164)) = box21995_9_gram140_run32 := by decide +kernel

private def box21995_9_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram140_run32.bind (run row21995Orientation.signs 4 0x974194b091b0b4a0))).map Grid.toRows)
private def box21995_9_gram140_run64 : Option (Grid 12) := box21995_9_gram140_run64Rows.map Grid.ofRows
private theorem box21995_9_gram140_run64_eq : (box21995_9_gram140_run32.bind (run row21995Orientation.signs 4 0x974194b091b0b4a0)) = box21995_9_gram140_run64 := by decide +kernel

private theorem box21995_9_gram140_run : box21995_9_gram138_right.bind (run row21995Orientation.signs 68 0x974194b091b0b4a0946074ba71ba97b8a087a164a854a5b39083845361b260b24372a5b174b154b140b1b781547143517051b741a6b0b690b46074ba71baa3b8a08773858475a16498b385b380b39083a8b261b260b2b732753254b142b140b1a6b0b690b460b31074baa087738598b385b382b380b3a8b2a0b260b2b732753240b1b351b251b051) = box21995_9_gram140_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0x974194b091b0b4a0946074ba71ba97b8a087a164a854a5b39083845361b260b24372a5b174b154b140b1b781547143517051b741a6b0b690b46074ba71baa3b8a08773858475a16498b385b380b39083a8b261b260b2b732753254b142b140b1a6b0b690b460b31074baa087738598b385b382b380b3a8b2a0b260b2b732753240b1b351b251b051 box21995_9_gram140_run0_eq (run_from_eq row21995Orientation.signs 32 4 0x974194b091b0b4a0946074ba71ba97b8a087a164a854a5b39083845361b260b24372a5b174b154b140b1b781547143517051b741a6b0b690b46074ba71baa3b8a08773858475a164 box21995_9_gram140_run32_eq (box21995_9_gram140_run64_eq))

def box21995_9_gram140 : Tree 12 := .close 68 0x974194b091b0b4a0946074ba71ba97b8a087a164a854a5b39083845361b260b24372a5b174b154b140b1b781547143517051b741a6b0b690b46074ba71baa3b8a08773858475a16498b385b380b39083a8b261b260b2b732753254b142b140b1a6b0b690b460b31074baa087738598b385b382b380b3a8b2a0b260b2b732753240b1b351b251b051
private theorem box21995_9_gram140_checked : box21995_9_gram140.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram138_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram140_run (by decide +kernel)

def box21995_9_gram138 : Tree 12 := .split 38 0x84a77385753274ba7385b7327532738575327385753273857052753274b1b46073857532b690738560b271327032b690b7207120321082b390838053a8b27032b351b251b051325021505310 1 11 (106289080761636) box21995_9_gram139 box21995_9_gram140
private theorem box21995_9_gram138_checked : box21995_9_gram138.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram137_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram138_run box21995_9_gram138_left_eq box21995_9_gram138_right_eq box21995_9_gram139_checked box21995_9_gram140_checked

private def box21995_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram137_right.bind (run row21995Orientation.signs 21 0x40b1b460b69082b360b2705275327032b690712032107385908380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram141_run0 : Option (Grid 12) := box21995_9_gram141_run0Rows.map Grid.ofRows
private theorem box21995_9_gram141_run0_eq : (box21995_9_gram137_right.bind (run row21995Orientation.signs 21 0x40b1b460b69082b360b2705275327032b690712032107385908380537032b351b251b051325021505310)) = box21995_9_gram141_run0 := by decide +kernel

private theorem box21995_9_gram141_run : box21995_9_gram137_right.bind (run row21995Orientation.signs 21 0x40b1b460b69082b360b2705275327032b690712032107385908380537032b351b251b051325021505310) = box21995_9_gram141_run0 :=
  box21995_9_gram141_run0_eq

private def box21995_9_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram141_run0 0 0 1 11 (106289080761636) false).map Grid.toRows)
private def box21995_9_gram141_left : Option (Grid 12) := box21995_9_gram141_leftRows.map Grid.ofRows
private theorem box21995_9_gram141_left_eq : splitChild? row21995Orientation.signs box21995_9_gram141_run0 0 0 1 11 (106289080761636) false = box21995_9_gram141_left := by decide +kernel

private def box21995_9_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram141_run0 0 0 1 11 (106289080761636) true).map Grid.toRows)
private def box21995_9_gram141_right : Option (Grid 12) := box21995_9_gram141_rightRows.map Grid.ofRows
private theorem box21995_9_gram141_right_eq : splitChild? row21995Orientation.signs box21995_9_gram141_run0 0 0 1 11 (106289080761636) true = box21995_9_gram141_right := by decide +kernel

private def box21995_9_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram141_left.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1a271b46071baa187a1947194a16440b1a6b091b061b0b690b460946074ba97b898b3a2b3a0b3908360b2b73240b1b690b460b720b310a3b8738598b3a8b2a0b260b285b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_9_gram142_run0 : Option (Grid 12) := box21995_9_gram142_run0Rows.map Grid.ofRows
private theorem box21995_9_gram142_run0_eq : (box21995_9_gram141_left.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1a271b46071baa187a1947194a16440b1a6b091b061b0b690b460946074ba97b898b3a2b3a0b3908360b2b73240b1b690b460b720b310a3b8738598b3a8b2a0b260b285b140b1b351b251b051b460)) = box21995_9_gram142_run0 := by decide +kernel

private def box21995_9_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram142_run0.bind (run row21995Orientation.signs 11 0xb0a4a072a2b140b1a271b46071baa187a1947194a164))).map Grid.toRows)
private def box21995_9_gram142_run32 : Option (Grid 12) := box21995_9_gram142_run32Rows.map Grid.ofRows
private theorem box21995_9_gram142_run32_eq : (box21995_9_gram142_run0.bind (run row21995Orientation.signs 11 0xb0a4a072a2b140b1a271b46071baa187a1947194a164)) = box21995_9_gram142_run32 := by decide +kernel

private theorem box21995_9_gram142_run : box21995_9_gram141_left.bind (run row21995Orientation.signs 43 0xb0a4a072a2b140b1a271b46071baa187a1947194a16440b1a6b091b061b0b690b460946074ba97b898b3a2b3a0b3908360b2b73240b1b690b460b720b310a3b8738598b3a8b2a0b260b285b140b1b351b251b051b460) = box21995_9_gram142_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xb0a4a072a2b140b1a271b46071baa187a1947194a16440b1a6b091b061b0b690b460946074ba97b898b3a2b3a0b3908360b2b73240b1b690b460b720b310a3b8738598b3a8b2a0b260b285b140b1b351b251b051b460 box21995_9_gram142_run0_eq (box21995_9_gram142_run32_eq)

def box21995_9_gram142 : Tree 12 := .close 43 0xb0a4a072a2b140b1a271b46071baa187a1947194a16440b1a6b091b061b0b690b460946074ba97b898b3a2b3a0b3908360b2b73240b1b690b460b720b310a3b8738598b3a8b2a0b260b285b140b1b351b251b051b460
private theorem box21995_9_gram142_checked : box21995_9_gram142.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram141_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram142_run (by decide +kernel)

private def box21995_9_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram141_right.bind (run row21995Orientation.signs 32 0x71a4a174a164745361b24372753242b174919781987154714351974142319721732191b0b690a690b460946074baa187a087738543757194a09492839083b732753254b140b1a891a091b460946074ba97b8a1b57385a16498b3a5b385b382b380b3908361b260b2b73240b1a6b091b0b690b460b720b310a3b8a087738598b385b380b38253a8b2a0b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_9_gram143_run0 : Option (Grid 12) := box21995_9_gram143_run0Rows.map Grid.ofRows
private theorem box21995_9_gram143_run0_eq : (box21995_9_gram141_right.bind (run row21995Orientation.signs 32 0x71a4a174a164745361b24372753242b174919781987154714351974142319721732191b0b690a690b460946074baa187a087738543757194a09492839083b732753254b140b1a891a091b460946074ba97b8a1b57385a16498b3a5b385b382b380b3908361b260b2b73240b1a6b091b0b690b460b720b310a3b8a087738598b385b380b38253a8b2a0b260b240b1b351b251b051b460)) = box21995_9_gram143_run0 := by decide +kernel

private def box21995_9_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram143_run0.bind (run row21995Orientation.signs 32 0x71a4a174a164745361b24372753242b174919781987154714351974142319721732191b0b690a690b460946074baa187a087738543757194a09492839083b732753254b140b1a891a091b460946074ba97b8a1b57385))).map Grid.toRows)
private def box21995_9_gram143_run32 : Option (Grid 12) := box21995_9_gram143_run32Rows.map Grid.ofRows
private theorem box21995_9_gram143_run32_eq : (box21995_9_gram143_run0.bind (run row21995Orientation.signs 32 0x71a4a174a164745361b24372753242b174919781987154714351974142319721732191b0b690a690b460946074baa187a087738543757194a09492839083b732753254b140b1a891a091b460946074ba97b8a1b57385)) = box21995_9_gram143_run32 := by decide +kernel

private def box21995_9_gram143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram143_run32.bind (run row21995Orientation.signs 11 0x71a4a174a164745361b24372753242b1749197819871))).map Grid.toRows)
private def box21995_9_gram143_run64 : Option (Grid 12) := box21995_9_gram143_run64Rows.map Grid.ofRows
private theorem box21995_9_gram143_run64_eq : (box21995_9_gram143_run32.bind (run row21995Orientation.signs 11 0x71a4a174a164745361b24372753242b1749197819871)) = box21995_9_gram143_run64 := by decide +kernel

private theorem box21995_9_gram143_run : box21995_9_gram141_right.bind (run row21995Orientation.signs 75 0x71a4a174a164745361b24372753242b174919781987154714351974142319721732191b0b690a690b460946074baa187a087738543757194a09492839083b732753254b140b1a891a091b460946074ba97b8a1b57385a16498b3a5b385b382b380b3908361b260b2b73240b1a6b091b0b690b460b720b310a3b8a087738598b385b380b38253a8b2a0b260b240b1b351b251b051b460) = box21995_9_gram143_run64 :=
  run_from_eq row21995Orientation.signs 32 43 0x71a4a174a164745361b24372753242b174919781987154714351974142319721732191b0b690a690b460946074baa187a087738543757194a09492839083b732753254b140b1a891a091b460946074ba97b8a1b57385a16498b3a5b385b382b380b3908361b260b2b73240b1a6b091b0b690b460b720b310a3b8a087738598b385b380b38253a8b2a0b260b240b1b351b251b051b460 box21995_9_gram143_run0_eq (run_from_eq row21995Orientation.signs 32 11 0x71a4a174a164745361b24372753242b174919781987154714351974142319721732191b0b690a690b460946074baa187a087738543757194a09492839083b732753254b140b1a891a091b460946074ba97b8a1b57385 box21995_9_gram143_run32_eq (box21995_9_gram143_run64_eq))

def box21995_9_gram143 : Tree 12 := .close 75 0x71a4a174a164745361b24372753242b174919781987154714351974142319721732191b0b690a690b460946074baa187a087738543757194a09492839083b732753254b140b1a891a091b460946074ba97b8a1b57385a16498b3a5b385b382b380b3908361b260b2b73240b1a6b091b0b690b460b720b310a3b8a087738598b385b380b38253a8b2a0b260b240b1b351b251b051b460
private theorem box21995_9_gram143_checked : box21995_9_gram143.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram141_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram143_run (by decide +kernel)

def box21995_9_gram141 : Tree 12 := .split 21 0x40b1b460b69082b360b2705275327032b690712032107385908380537032b351b251b051325021505310 1 11 (106289080761636) box21995_9_gram142 box21995_9_gram143
private theorem box21995_9_gram141_checked : box21995_9_gram141.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram137_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram141_run box21995_9_gram141_left_eq box21995_9_gram141_right_eq box21995_9_gram142_checked box21995_9_gram143_checked

def box21995_9_gram137 : Tree 12 := .split 1 0x85b1 0 5 (191362525401392) box21995_9_gram138 box21995_9_gram141
private theorem box21995_9_gram137_checked : box21995_9_gram137.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram136_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram137_run box21995_9_gram137_left_eq box21995_9_gram137_right_eq box21995_9_gram138_checked box21995_9_gram141_checked

private def box21995_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram136_right.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_9_gram144_run0 : Option (Grid 12) := box21995_9_gram144_run0Rows.map Grid.ofRows
private theorem box21995_9_gram144_run0_eq : (box21995_9_gram136_right.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_9_gram144_run0 := by decide +kernel

private theorem box21995_9_gram144_run : box21995_9_gram136_right.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_9_gram144_run0 :=
  box21995_9_gram144_run0_eq

private def box21995_9_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram144_run0 0 0 0 5 (191362525401392) false).map Grid.toRows)
private def box21995_9_gram144_left : Option (Grid 12) := box21995_9_gram144_leftRows.map Grid.ofRows
private theorem box21995_9_gram144_left_eq : splitChild? row21995Orientation.signs box21995_9_gram144_run0 0 0 0 5 (191362525401392) false = box21995_9_gram144_left := by decide +kernel

private def box21995_9_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram144_run0 0 0 0 5 (191362525401392) true).map Grid.toRows)
private def box21995_9_gram144_right : Option (Grid 12) := box21995_9_gram144_rightRows.map Grid.ofRows
private theorem box21995_9_gram144_right_eq : splitChild? row21995Orientation.signs box21995_9_gram144_run0 0 0 0 5 (191362525401392) true = box21995_9_gram144_right := by decide +kernel

private def box21995_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram144_left.bind (run row21995Orientation.signs 32 0xb164b47174bab781b741b46074ba719440b19781b451b690b460946074ba719461b260b2b73240b197815471b46074ba73857194b690b460946074ba97b860b2b732753254b17491b690b460946097b860b291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram145_run0 : Option (Grid 12) := box21995_9_gram145_run0Rows.map Grid.ofRows
private theorem box21995_9_gram145_run0_eq : (box21995_9_gram144_left.bind (run row21995Orientation.signs 32 0xb164b47174bab781b741b46074ba719440b19781b451b690b460946074ba719461b260b2b73240b197815471b46074ba73857194b690b460946074ba97b860b2b732753254b17491b690b460946097b860b291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310)) = box21995_9_gram145_run0 := by decide +kernel

private def box21995_9_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram145_run0.bind (run row21995Orientation.signs 27 0xb164b47174bab781b741b46074ba719440b19781b451b690b460946074ba719461b260b2b73240b197815471b46074ba73857194b690))).map Grid.toRows)
private def box21995_9_gram145_run32 : Option (Grid 12) := box21995_9_gram145_run32Rows.map Grid.ofRows
private theorem box21995_9_gram145_run32_eq : (box21995_9_gram145_run0.bind (run row21995Orientation.signs 27 0xb164b47174bab781b741b46074ba719440b19781b451b690b460946074ba719461b260b2b73240b197815471b46074ba73857194b690)) = box21995_9_gram145_run32 := by decide +kernel

private theorem box21995_9_gram145_run : box21995_9_gram144_left.bind (run row21995Orientation.signs 59 0xb164b47174bab781b741b46074ba719440b19781b451b690b460946074ba719461b260b2b73240b197815471b46074ba73857194b690b460946074ba97b860b2b732753254b17491b690b460946097b860b291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310) = box21995_9_gram145_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0xb164b47174bab781b741b46074ba719440b19781b451b690b460946074ba719461b260b2b73240b197815471b46074ba73857194b690b460946074ba97b860b2b732753254b17491b690b460946097b860b291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310 box21995_9_gram145_run0_eq (box21995_9_gram145_run32_eq)

def box21995_9_gram145 : Tree 12 := .close 59 0xb164b47174bab781b741b46074ba719440b19781b451b690b460946074ba719461b260b2b73240b197815471b46074ba73857194b690b460946074ba97b860b2b732753254b17491b690b460946097b860b291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310
private theorem box21995_9_gram145_checked : box21995_9_gram145.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram144_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram145_run (by decide +kernel)

private def box21995_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram144_right.bind (run row21995Orientation.signs 32 0xb7a474b1b781b471b741b46074ba719440b1b7819781b451b74174ba719497815471b741b721b460946074ba7194b73254b140b19781b460946074ba7385719440b17491b460946074ba97b840b1b46040b1b690b46060b2b732753291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram146_run0 : Option (Grid 12) := box21995_9_gram146_run0Rows.map Grid.ofRows
private theorem box21995_9_gram146_run0_eq : (box21995_9_gram144_right.bind (run row21995Orientation.signs 32 0xb7a474b1b781b471b741b46074ba719440b1b7819781b451b74174ba719497815471b741b721b460946074ba7194b73254b140b19781b460946074ba7385719440b17491b460946074ba97b840b1b46040b1b690b46060b2b732753291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310)) = box21995_9_gram146_run0 := by decide +kernel

private def box21995_9_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram146_run0.bind (run row21995Orientation.signs 32 0xb7a474b1b781b471b741b46074ba719440b1b7819781b451b74174ba719497815471b741b721b460946074ba7194b73254b140b19781b460946074ba73857194))).map Grid.toRows)
private def box21995_9_gram146_run32 : Option (Grid 12) := box21995_9_gram146_run32Rows.map Grid.ofRows
private theorem box21995_9_gram146_run32_eq : (box21995_9_gram146_run0.bind (run row21995Orientation.signs 32 0xb7a474b1b781b471b741b46074ba719440b1b7819781b451b74174ba719497815471b741b721b460946074ba7194b73254b140b19781b460946074ba73857194)) = box21995_9_gram146_run32 := by decide +kernel

private theorem box21995_9_gram146_run : box21995_9_gram144_right.bind (run row21995Orientation.signs 64 0xb7a474b1b781b471b741b46074ba719440b1b7819781b451b74174ba719497815471b741b721b460946074ba7194b73254b140b19781b460946074ba7385719440b17491b460946074ba97b840b1b46040b1b690b46060b2b732753291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310) = box21995_9_gram146_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0xb7a474b1b781b471b741b46074ba719440b1b7819781b451b74174ba719497815471b741b721b460946074ba7194b73254b140b19781b460946074ba7385719440b17491b460946074ba97b840b1b46040b1b690b46060b2b732753291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310 box21995_9_gram146_run0_eq (box21995_9_gram146_run32_eq)

def box21995_9_gram146 : Tree 12 := .close 64 0xb7a474b1b781b471b741b46074ba719440b1b7819781b451b74174ba719497815471b741b721b460946074ba7194b73254b140b19781b460946074ba7385719440b17491b460946074ba97b840b1b46040b1b690b46060b2b732753291b0b690b72071203210738598b385b39083805360b27032b351b251b051325021505310
private theorem box21995_9_gram146_checked : box21995_9_gram146.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram144_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram146_run (by decide +kernel)

def box21995_9_gram144 : Tree 12 := .split 2 0xb690b051 0 5 (191362525401392) box21995_9_gram145 box21995_9_gram146
private theorem box21995_9_gram144_checked : box21995_9_gram144.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram136_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram144_run box21995_9_gram144_left_eq box21995_9_gram144_right_eq box21995_9_gram145_checked box21995_9_gram146_checked

def box21995_9_gram136 : Tree 12 := .split 0 0x0 1 11 (109150172965075) box21995_9_gram137 box21995_9_gram144
theorem box21995_9_gram136_checked : box21995_9_gram136.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram135_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram136_run box21995_9_gram136_left_eq box21995_9_gram136_right_eq box21995_9_gram137_checked box21995_9_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
