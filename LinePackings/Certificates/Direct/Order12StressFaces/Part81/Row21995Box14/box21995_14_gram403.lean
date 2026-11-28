module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram402_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_14_gram403_run0 : Option (Grid 12) := box21995_14_gram403_run0Rows.map Grid.ofRows
private theorem box21995_14_gram403_run0_eq : (box21995_14_gram402_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_14_gram403_run0 := by decide +kernel

private theorem box21995_14_gram403_run : box21995_14_gram402_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_14_gram403_run0 :=
  box21995_14_gram403_run0_eq

private def box21995_14_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram403_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram403_left : Option (Grid 12) := box21995_14_gram403_leftRows.map Grid.ofRows
private theorem box21995_14_gram403_left_eq : splitChild? row21995Orientation.signs box21995_14_gram403_run0 0 0 0 5 (182474960625252) false = box21995_14_gram403_left := by decide +kernel

private def box21995_14_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram403_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram403_right : Option (Grid 12) := box21995_14_gram403_rightRows.map Grid.ofRows
private theorem box21995_14_gram403_right_eq : splitChild? row21995Orientation.signs box21995_14_gram403_run0 0 0 0 5 (182474960625252) true = box21995_14_gram403_right := by decide +kernel

private def box21995_14_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram403_left.bind (run row21995Orientation.signs 20 0x705275327132a087738570527532703271203210738580b3908380537032b351b051325021505310))).map Grid.toRows)
private def box21995_14_gram404_run0 : Option (Grid 12) := box21995_14_gram404_run0Rows.map Grid.ofRows
private theorem box21995_14_gram404_run0_eq : (box21995_14_gram403_left.bind (run row21995Orientation.signs 20 0x705275327132a087738570527532703271203210738580b3908380537032b351b051325021505310)) = box21995_14_gram404_run0 := by decide +kernel

private theorem box21995_14_gram404_run : box21995_14_gram403_left.bind (run row21995Orientation.signs 20 0x705275327132a087738570527532703271203210738580b3908380537032b351b051325021505310) = box21995_14_gram404_run0 :=
  box21995_14_gram404_run0_eq

private def box21995_14_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram404_run0 0 0 1 11 (117983386924424) false).map Grid.toRows)
private def box21995_14_gram404_left : Option (Grid 12) := box21995_14_gram404_leftRows.map Grid.ofRows
private theorem box21995_14_gram404_left_eq : splitChild? row21995Orientation.signs box21995_14_gram404_run0 0 0 1 11 (117983386924424) false = box21995_14_gram404_left := by decide +kernel

private def box21995_14_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram404_run0 0 0 1 11 (117983386924424) true).map Grid.toRows)
private def box21995_14_gram404_right : Option (Grid 12) := box21995_14_gram404_rightRows.map Grid.ofRows
private theorem box21995_14_gram404_right_eq : splitChild? row21995Orientation.signs box21995_14_gram404_run0 0 0 1 11 (117983386924424) true = box21995_14_gram404_right := by decide +kernel

private def box21995_14_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram404_left.bind (run row21995Orientation.signs 13 0xb69060b2b69082b3908360b2b690b31098b380b3b351b251b051))).map Grid.toRows)
private def box21995_14_gram405_run0 : Option (Grid 12) := box21995_14_gram405_run0Rows.map Grid.ofRows
private theorem box21995_14_gram405_run0_eq : (box21995_14_gram404_left.bind (run row21995Orientation.signs 13 0xb69060b2b69082b3908360b2b690b31098b380b3b351b251b051)) = box21995_14_gram405_run0 := by decide +kernel

private theorem box21995_14_gram405_run : box21995_14_gram404_left.bind (run row21995Orientation.signs 13 0xb69060b2b69082b3908360b2b690b31098b380b3b351b251b051) = box21995_14_gram405_run0 :=
  box21995_14_gram405_run0_eq

private def box21995_14_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram405_run0 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram405_left : Option (Grid 12) := box21995_14_gram405_leftRows.map Grid.ofRows
private theorem box21995_14_gram405_left_eq : splitChild? row21995Orientation.signs box21995_14_gram405_run0 0 0 0 5 (179789514513526) false = box21995_14_gram405_left := by decide +kernel

private def box21995_14_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram405_run0 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram405_right : Option (Grid 12) := box21995_14_gram405_rightRows.map Grid.ofRows
private theorem box21995_14_gram405_right_eq : splitChild? row21995Orientation.signs box21995_14_gram405_run0 0 0 0 5 (179789514513526) true = box21995_14_gram405_right := by decide +kernel

private def box21995_14_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram405_left.bind (run row21995Orientation.signs 32 0x978198719761764174ba71baa197a16461b26172b76297627642b732813242b176919781b471a6b0b690b46074ba71baa197a0977385a164a06485b392b382b361b260b2b732753274919781a6b091b061b0b690b46094608130b7207120b310321097b8a087738598b385b380b3908382538053a8b2a0b260b27052b7327532713290b1b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram406_run0 : Option (Grid 12) := box21995_14_gram406_run0Rows.map Grid.ofRows
private theorem box21995_14_gram406_run0_eq : (box21995_14_gram405_left.bind (run row21995Orientation.signs 32 0x978198719761764174ba71baa197a16461b26172b76297627642b732813242b176919781b471a6b0b690b46074ba71baa197a0977385a164a06485b392b382b361b260b2b732753274919781a6b091b061b0b690b46094608130b7207120b310321097b8a087738598b385b380b3908382538053a8b2a0b260b27052b7327532713290b1b351b251b0517321325021505310)) = box21995_14_gram406_run0 := by decide +kernel

private def box21995_14_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram406_run0.bind (run row21995Orientation.signs 32 0x978198719761764174ba71baa197a16461b26172b76297627642b732813242b176919781b471a6b0b690b46074ba71baa197a0977385a164a06485b392b382b361b260b2b732753274919781a6b091b061b0))).map Grid.toRows)
private def box21995_14_gram406_run32 : Option (Grid 12) := box21995_14_gram406_run32Rows.map Grid.ofRows
private theorem box21995_14_gram406_run32_eq : (box21995_14_gram406_run0.bind (run row21995Orientation.signs 32 0x978198719761764174ba71baa197a16461b26172b76297627642b732813242b176919781b471a6b0b690b46074ba71baa197a0977385a164a06485b392b382b361b260b2b732753274919781a6b091b061b0)) = box21995_14_gram406_run32 := by decide +kernel

private def box21995_14_gram406_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram406_run32.bind (run row21995Orientation.signs 9 0x978198719761764174ba71baa197a16461b2))).map Grid.toRows)
private def box21995_14_gram406_run64 : Option (Grid 12) := box21995_14_gram406_run64Rows.map Grid.ofRows
private theorem box21995_14_gram406_run64_eq : (box21995_14_gram406_run32.bind (run row21995Orientation.signs 9 0x978198719761764174ba71baa197a16461b2)) = box21995_14_gram406_run64 := by decide +kernel

private theorem box21995_14_gram406_run : box21995_14_gram405_left.bind (run row21995Orientation.signs 73 0x978198719761764174ba71baa197a16461b26172b76297627642b732813242b176919781b471a6b0b690b46074ba71baa197a0977385a164a06485b392b382b361b260b2b732753274919781a6b091b061b0b690b46094608130b7207120b310321097b8a087738598b385b380b3908382538053a8b2a0b260b27052b7327532713290b1b351b251b0517321325021505310) = box21995_14_gram406_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0x978198719761764174ba71baa197a16461b26172b76297627642b732813242b176919781b471a6b0b690b46074ba71baa197a0977385a164a06485b392b382b361b260b2b732753274919781a6b091b061b0b690b46094608130b7207120b310321097b8a087738598b385b380b3908382538053a8b2a0b260b27052b7327532713290b1b351b251b0517321325021505310 box21995_14_gram406_run0_eq (run_from_eq row21995Orientation.signs 32 9 0x978198719761764174ba71baa197a16461b26172b76297627642b732813242b176919781b471a6b0b690b46074ba71baa197a0977385a164a06485b392b382b361b260b2b732753274919781a6b091b061b0 box21995_14_gram406_run32_eq (box21995_14_gram406_run64_eq))

def box21995_14_gram406 : Tree 12 := .close 73 0x978198719761764174ba71baa197a16461b26172b76297627642b732813242b176919781b471a6b0b690b46074ba71baa197a0977385a164a06485b392b382b361b260b2b732753274919781a6b091b061b0b690b46094608130b7207120b310321097b8a087738598b385b380b3908382538053a8b2a0b260b27052b7327532713290b1b351b251b0517321325021505310
private theorem box21995_14_gram406_checked : box21995_14_gram406.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram405_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram406_run (by decide +kernel)

private def box21995_14_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram405_right.bind (run row21995Orientation.signs 32 0x764174ba71baa197a164764242b176917491b7819781b721a6b0b690b46074ba71baa197a087a164a06498b3a8b261b260b2b732a6b091b061b0b690b46094608130b7207120b310321097b8a087738585b382b380b390838053a8b2a0b260b27052b7327532b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram407_run0 : Option (Grid 12) := box21995_14_gram407_run0Rows.map Grid.ofRows
private theorem box21995_14_gram407_run0_eq : (box21995_14_gram405_right.bind (run row21995Orientation.signs 32 0x764174ba71baa197a164764242b176917491b7819781b721a6b0b690b46074ba71baa197a087a164a06498b3a8b261b260b2b732a6b091b061b0b690b46094608130b7207120b310321097b8a087738585b382b380b390838053a8b2a0b260b27052b7327532b351b251b0517321325021505310)) = box21995_14_gram407_run0 := by decide +kernel

private def box21995_14_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram407_run0.bind (run row21995Orientation.signs 26 0x764174ba71baa197a164764242b176917491b7819781b721a6b0b690b46074ba71baa197a087a164a06498b3a8b261b260b2b732))).map Grid.toRows)
private def box21995_14_gram407_run32 : Option (Grid 12) := box21995_14_gram407_run32Rows.map Grid.ofRows
private theorem box21995_14_gram407_run32_eq : (box21995_14_gram407_run0.bind (run row21995Orientation.signs 26 0x764174ba71baa197a164764242b176917491b7819781b721a6b0b690b46074ba71baa197a087a164a06498b3a8b261b260b2b732)) = box21995_14_gram407_run32 := by decide +kernel

private theorem box21995_14_gram407_run : box21995_14_gram405_right.bind (run row21995Orientation.signs 58 0x764174ba71baa197a164764242b176917491b7819781b721a6b0b690b46074ba71baa197a087a164a06498b3a8b261b260b2b732a6b091b061b0b690b46094608130b7207120b310321097b8a087738585b382b380b390838053a8b2a0b260b27052b7327532b351b251b0517321325021505310) = box21995_14_gram407_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0x764174ba71baa197a164764242b176917491b7819781b721a6b0b690b46074ba71baa197a087a164a06498b3a8b261b260b2b732a6b091b061b0b690b46094608130b7207120b310321097b8a087738585b382b380b390838053a8b2a0b260b27052b7327532b351b251b0517321325021505310 box21995_14_gram407_run0_eq (box21995_14_gram407_run32_eq)

def box21995_14_gram407 : Tree 12 := .close 58 0x764174ba71baa197a164764242b176917491b7819781b721a6b0b690b46074ba71baa197a087a164a06498b3a8b261b260b2b732a6b091b061b0b690b46094608130b7207120b310321097b8a087738585b382b380b390838053a8b2a0b260b27052b7327532b351b251b0517321325021505310
private theorem box21995_14_gram407_checked : box21995_14_gram407.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram405_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram407_run (by decide +kernel)

def box21995_14_gram405 : Tree 12 := .split 13 0xb69060b2b69082b3908360b2b690b31098b380b3b351b251b051 0 5 (179789514513526) box21995_14_gram406 box21995_14_gram407
private theorem box21995_14_gram405_checked : box21995_14_gram405.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram404_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram405_run box21995_14_gram405_left_eq box21995_14_gram405_right_eq box21995_14_gram406_checked box21995_14_gram407_checked

private def box21995_14_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram404_right.bind (run row21995Orientation.signs 16 0xb69060b2b69060b29781b69097b898b360b291b0b690b720b31090b1b251b051))).map Grid.toRows)
private def box21995_14_gram408_run0 : Option (Grid 12) := box21995_14_gram408_run0Rows.map Grid.ofRows
private theorem box21995_14_gram408_run0_eq : (box21995_14_gram404_right.bind (run row21995Orientation.signs 16 0xb69060b2b69060b29781b69097b898b360b291b0b690b720b31090b1b251b051)) = box21995_14_gram408_run0 := by decide +kernel

private theorem box21995_14_gram408_run : box21995_14_gram404_right.bind (run row21995Orientation.signs 16 0xb69060b2b69060b29781b69097b898b360b291b0b690b720b31090b1b251b051) = box21995_14_gram408_run0 :=
  box21995_14_gram408_run0_eq

private def box21995_14_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram408_run0 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram408_left : Option (Grid 12) := box21995_14_gram408_leftRows.map Grid.ofRows
private theorem box21995_14_gram408_left_eq : splitChild? row21995Orientation.signs box21995_14_gram408_run0 0 0 0 5 (179789514513526) false = box21995_14_gram408_left := by decide +kernel

private def box21995_14_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram408_run0 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram408_right : Option (Grid 12) := box21995_14_gram408_rightRows.map Grid.ofRows
private theorem box21995_14_gram408_right_eq : splitChild? row21995Orientation.signs box21995_14_gram408_run0 0 0 0 5 (179789514513526) true = box21995_14_gram408_right := by decide +kernel

private def box21995_14_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram408_left.bind (run row21995Orientation.signs 32 0xb1a771a4a174a16461b274919781b721a6b0b690946074ba71baa197a097a164a06461b260b2b73240919781a6b091b0b690b46094608130b7207120321097b8a097738598b385b380b390838053a0b260b27052b7327532713290b1b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram409_run0 : Option (Grid 12) := box21995_14_gram409_run0Rows.map Grid.ofRows
private theorem box21995_14_gram409_run0_eq : (box21995_14_gram408_left.bind (run row21995Orientation.signs 32 0xb1a771a4a174a16461b274919781b721a6b0b690946074ba71baa197a097a164a06461b260b2b73240919781a6b091b0b690b46094608130b7207120321097b8a097738598b385b380b390838053a0b260b27052b7327532713290b1b351b251b0517321325021505310)) = box21995_14_gram409_run0 := by decide +kernel

private def box21995_14_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram409_run0.bind (run row21995Orientation.signs 21 0xb1a771a4a174a16461b274919781b721a6b0b690946074ba71baa197a097a164a06461b260b2b7324091))).map Grid.toRows)
private def box21995_14_gram409_run32 : Option (Grid 12) := box21995_14_gram409_run32Rows.map Grid.ofRows
private theorem box21995_14_gram409_run32_eq : (box21995_14_gram409_run0.bind (run row21995Orientation.signs 21 0xb1a771a4a174a16461b274919781b721a6b0b690946074ba71baa197a097a164a06461b260b2b7324091)) = box21995_14_gram409_run32 := by decide +kernel

private theorem box21995_14_gram409_run : box21995_14_gram408_left.bind (run row21995Orientation.signs 53 0xb1a771a4a174a16461b274919781b721a6b0b690946074ba71baa197a097a164a06461b260b2b73240919781a6b091b0b690b46094608130b7207120321097b8a097738598b385b380b390838053a0b260b27052b7327532713290b1b351b251b0517321325021505310) = box21995_14_gram409_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0xb1a771a4a174a16461b274919781b721a6b0b690946074ba71baa197a097a164a06461b260b2b73240919781a6b091b0b690b46094608130b7207120321097b8a097738598b385b380b390838053a0b260b27052b7327532713290b1b351b251b0517321325021505310 box21995_14_gram409_run0_eq (box21995_14_gram409_run32_eq)

def box21995_14_gram409 : Tree 12 := .close 53 0xb1a771a4a174a16461b274919781b721a6b0b690946074ba71baa197a097a164a06461b260b2b73240919781a6b091b0b690b46094608130b7207120321097b8a097738598b385b380b390838053a0b260b27052b7327532713290b1b351b251b0517321325021505310
private theorem box21995_14_gram409_checked : box21995_14_gram409.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram408_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram409_run (by decide +kernel)

private def box21995_14_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram408_right.bind (run row21995Orientation.signs 32 0xb1a771a4a174a16474919781b721a6b0b690946074ba71baa197a097a164a06461b260b2a6b091b0b690b460b720712097b8a09798b39083805360b27052b7327532b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram410_run0 : Option (Grid 12) := box21995_14_gram410_run0Rows.map Grid.ofRows
private theorem box21995_14_gram410_run0_eq : (box21995_14_gram408_right.bind (run row21995Orientation.signs 32 0xb1a771a4a174a16474919781b721a6b0b690946074ba71baa197a097a164a06461b260b2a6b091b0b690b460b720712097b8a09798b39083805360b27052b7327532b351b251b0517321325021505310)) = box21995_14_gram410_run0 := by decide +kernel

private def box21995_14_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram410_run0.bind (run row21995Orientation.signs 8 0xb1a771a4a174a16474919781b721a6b0))).map Grid.toRows)
private def box21995_14_gram410_run32 : Option (Grid 12) := box21995_14_gram410_run32Rows.map Grid.ofRows
private theorem box21995_14_gram410_run32_eq : (box21995_14_gram410_run0.bind (run row21995Orientation.signs 8 0xb1a771a4a174a16474919781b721a6b0)) = box21995_14_gram410_run32 := by decide +kernel

private theorem box21995_14_gram410_run : box21995_14_gram408_right.bind (run row21995Orientation.signs 40 0xb1a771a4a174a16474919781b721a6b0b690946074ba71baa197a097a164a06461b260b2a6b091b0b690b460b720712097b8a09798b39083805360b27052b7327532b351b251b0517321325021505310) = box21995_14_gram410_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xb1a771a4a174a16474919781b721a6b0b690946074ba71baa197a097a164a06461b260b2a6b091b0b690b460b720712097b8a09798b39083805360b27052b7327532b351b251b0517321325021505310 box21995_14_gram410_run0_eq (box21995_14_gram410_run32_eq)

def box21995_14_gram410 : Tree 12 := .close 40 0xb1a771a4a174a16474919781b721a6b0b690946074ba71baa197a097a164a06461b260b2a6b091b0b690b460b720712097b8a09798b39083805360b27052b7327532b351b251b0517321325021505310
private theorem box21995_14_gram410_checked : box21995_14_gram410.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram408_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram410_run (by decide +kernel)

def box21995_14_gram408 : Tree 12 := .split 16 0xb69060b2b69060b29781b69097b898b360b291b0b690b720b31090b1b251b051 0 5 (179789514513526) box21995_14_gram409 box21995_14_gram410
private theorem box21995_14_gram408_checked : box21995_14_gram408.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram404_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram408_run box21995_14_gram408_left_eq box21995_14_gram408_right_eq box21995_14_gram409_checked box21995_14_gram410_checked

def box21995_14_gram404 : Tree 12 := .split 20 0x705275327132a087738570527532703271203210738580b3908380537032b351b051325021505310 1 11 (117983386924424) box21995_14_gram405 box21995_14_gram408
private theorem box21995_14_gram404_checked : box21995_14_gram404.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram403_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram404_run box21995_14_gram404_left_eq box21995_14_gram404_right_eq box21995_14_gram405_checked box21995_14_gram408_checked

private def box21995_14_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram403_right.bind (run row21995Orientation.signs 10 0x7532703271203210738580537032325021505310))).map Grid.toRows)
private def box21995_14_gram411_run0 : Option (Grid 12) := box21995_14_gram411_run0Rows.map Grid.ofRows
private theorem box21995_14_gram411_run0_eq : (box21995_14_gram403_right.bind (run row21995Orientation.signs 10 0x7532703271203210738580537032325021505310)) = box21995_14_gram411_run0 := by decide +kernel

private theorem box21995_14_gram411_run : box21995_14_gram403_right.bind (run row21995Orientation.signs 10 0x7532703271203210738580537032325021505310) = box21995_14_gram411_run0 :=
  box21995_14_gram411_run0_eq

private def box21995_14_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram411_run0 0 0 1 11 (117983386924424) false).map Grid.toRows)
private def box21995_14_gram411_left : Option (Grid 12) := box21995_14_gram411_leftRows.map Grid.ofRows
private theorem box21995_14_gram411_left_eq : splitChild? row21995Orientation.signs box21995_14_gram411_run0 0 0 1 11 (117983386924424) false = box21995_14_gram411_left := by decide +kernel

private def box21995_14_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram411_run0 0 0 1 11 (117983386924424) true).map Grid.toRows)
private def box21995_14_gram411_right : Option (Grid 12) := box21995_14_gram411_rightRows.map Grid.ofRows
private theorem box21995_14_gram411_right_eq : splitChild? row21995Orientation.signs box21995_14_gram411_run0 0 0 1 11 (117983386924424) true = box21995_14_gram411_right := by decide +kernel

private def box21995_14_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram411_left.bind (run row21995Orientation.signs 15 0xb69060b2b690908360b2b690738598b382b380b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram412_run0 : Option (Grid 12) := box21995_14_gram412_run0Rows.map Grid.ofRows
private theorem box21995_14_gram412_run0_eq : (box21995_14_gram411_left.bind (run row21995Orientation.signs 15 0xb69060b2b690908360b2b690738598b382b380b360b2b690b310b251b051)) = box21995_14_gram412_run0 := by decide +kernel

private theorem box21995_14_gram412_run : box21995_14_gram411_left.bind (run row21995Orientation.signs 15 0xb69060b2b690908360b2b690738598b382b380b360b2b690b310b251b051) = box21995_14_gram412_run0 :=
  box21995_14_gram412_run0_eq

private def box21995_14_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram412_run0 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram412_left : Option (Grid 12) := box21995_14_gram412_leftRows.map Grid.ofRows
private theorem box21995_14_gram412_left_eq : splitChild? row21995Orientation.signs box21995_14_gram412_run0 0 0 0 5 (185160406736977) false = box21995_14_gram412_left := by decide +kernel

private def box21995_14_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram412_run0 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram412_right : Option (Grid 12) := box21995_14_gram412_rightRows.map Grid.ofRows
private theorem box21995_14_gram412_right_eq : splitChild? row21995Orientation.signs box21995_14_gram412_run0 0 0 0 5 (185160406736977) true = box21995_14_gram412_right := by decide +kernel

private def box21995_14_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram412_left.bind (run row21995Orientation.signs 32 0x71bab1a7a197b7a4a16461b274919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b27052b7327532713240b17491a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b390838053a8b2a0b260b27052b7327532b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram413_run0 : Option (Grid 12) := box21995_14_gram413_run0Rows.map Grid.ofRows
private theorem box21995_14_gram413_run0_eq : (box21995_14_gram412_left.bind (run row21995Orientation.signs 32 0x71bab1a7a197b7a4a16461b274919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b27052b7327532713240b17491a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b390838053a8b2a0b260b27052b7327532b351b251b0517321325021505310)) = box21995_14_gram413_run0 := by decide +kernel

private def box21995_14_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram413_run0.bind (run row21995Orientation.signs 29 0x71bab1a7a197b7a4a16461b274919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b27052b7327532713240b1))).map Grid.toRows)
private def box21995_14_gram413_run32 : Option (Grid 12) := box21995_14_gram413_run32Rows.map Grid.ofRows
private theorem box21995_14_gram413_run32_eq : (box21995_14_gram413_run0.bind (run row21995Orientation.signs 29 0x71bab1a7a197b7a4a16461b274919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b27052b7327532713240b1)) = box21995_14_gram413_run32 := by decide +kernel

private theorem box21995_14_gram413_run : box21995_14_gram412_left.bind (run row21995Orientation.signs 61 0x71bab1a7a197b7a4a16461b274919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b27052b7327532713240b17491a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b390838053a8b2a0b260b27052b7327532b351b251b0517321325021505310) = box21995_14_gram413_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0x71bab1a7a197b7a4a16461b274919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b27052b7327532713240b17491a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b390838053a8b2a0b260b27052b7327532b351b251b0517321325021505310 box21995_14_gram413_run0_eq (box21995_14_gram413_run32_eq)

def box21995_14_gram413 : Tree 12 := .close 61 0x71bab1a7a197b7a4a16461b274919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b27052b7327532713240b17491a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b390838053a8b2a0b260b27052b7327532b351b251b0517321325021505310
private theorem box21995_14_gram413_checked : box21995_14_gram413.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram412_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram413_run (by decide +kernel)

private def box21995_14_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram412_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a4a16474919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b2b73240b174919781a6b091b0b690b4609460b7207120b310321097b8a087738585b382b380b390838053a8b2a0b260b2705275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram414_run0 : Option (Grid 12) := box21995_14_gram414_run0Rows.map Grid.ofRows
private theorem box21995_14_gram414_run0_eq : (box21995_14_gram412_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a4a16474919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b2b73240b174919781a6b091b0b690b4609460b7207120b310321097b8a087738585b382b380b390838053a8b2a0b260b2705275327132b351b251b051325021505310)) = box21995_14_gram414_run0 := by decide +kernel

private def box21995_14_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram414_run0.bind (run row21995Orientation.signs 23 0xb1a7a187b7a4a16474919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b2b732))).map Grid.toRows)
private def box21995_14_gram414_run32 : Option (Grid 12) := box21995_14_gram414_run32Rows.map Grid.ofRows
private theorem box21995_14_gram414_run32_eq : (box21995_14_gram414_run0.bind (run row21995Orientation.signs 23 0xb1a7a187b7a4a16474919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b2b732)) = box21995_14_gram414_run32 := by decide +kernel

private theorem box21995_14_gram414_run : box21995_14_gram412_right.bind (run row21995Orientation.signs 55 0xb1a7a187b7a4a16474919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b2b73240b174919781a6b091b0b690b4609460b7207120b310321097b8a087738585b382b380b390838053a8b2a0b260b2705275327132b351b251b051325021505310) = box21995_14_gram414_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0xb1a7a187b7a4a16474919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b2b73240b174919781a6b091b0b690b4609460b7207120b310321097b8a087738585b382b380b390838053a8b2a0b260b2705275327132b351b251b051325021505310 box21995_14_gram414_run0_eq (box21995_14_gram414_run32_eq)

def box21995_14_gram414 : Tree 12 := .close 55 0xb1a7a187b7a4a16474919781b471b721a6b0b690b460946074ba71baa197a087a164a06480b3a8b261b260b2b73240b174919781a6b091b0b690b4609460b7207120b310321097b8a087738585b382b380b390838053a8b2a0b260b2705275327132b351b251b051325021505310
private theorem box21995_14_gram414_checked : box21995_14_gram414.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram412_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram414_run (by decide +kernel)

def box21995_14_gram412 : Tree 12 := .split 15 0xb69060b2b690908360b2b690738598b382b380b360b2b690b310b251b051 0 5 (185160406736977) box21995_14_gram413 box21995_14_gram414
private theorem box21995_14_gram412_checked : box21995_14_gram412.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram411_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram412_run box21995_14_gram412_left_eq box21995_14_gram412_right_eq box21995_14_gram413_checked box21995_14_gram414_checked

private def box21995_14_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram411_right.bind (run row21995Orientation.signs 18 0xb690b46060b2b69060b2b69060b2b690908360b2738598b382b380b3b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram415_run0 : Option (Grid 12) := box21995_14_gram415_run0Rows.map Grid.ofRows
private theorem box21995_14_gram415_run0_eq : (box21995_14_gram411_right.bind (run row21995Orientation.signs 18 0xb690b46060b2b69060b2b69060b2b690908360b2738598b382b380b3b690b310b251b051)) = box21995_14_gram415_run0 := by decide +kernel

private theorem box21995_14_gram415_run : box21995_14_gram411_right.bind (run row21995Orientation.signs 18 0xb690b46060b2b69060b2b69060b2b690908360b2738598b382b380b3b690b310b251b051) = box21995_14_gram415_run0 :=
  box21995_14_gram415_run0_eq

private def box21995_14_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram415_run0 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram415_left : Option (Grid 12) := box21995_14_gram415_leftRows.map Grid.ofRows
private theorem box21995_14_gram415_left_eq : splitChild? row21995Orientation.signs box21995_14_gram415_run0 0 0 0 5 (185160406736977) false = box21995_14_gram415_left := by decide +kernel

private def box21995_14_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram415_run0 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram415_right : Option (Grid 12) := box21995_14_gram415_rightRows.map Grid.ofRows
private theorem box21995_14_gram415_right_eq : splitChild? row21995Orientation.signs box21995_14_gram415_run0 0 0 0 5 (185160406736977) true = box21995_14_gram415_right := by decide +kernel

private def box21995_14_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram415_left.bind (run row21995Orientation.signs 32 0xb1a771a4a174a164749197819741b721a6b0b69074ba71baa197a097a164a06461b260b2b732a6b091b0b690b46094608130b7207120b310321097b8a087738598b385b380b390838053a8b2a0b260b27052b73275327132b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram416_run0 : Option (Grid 12) := box21995_14_gram416_run0Rows.map Grid.ofRows
private theorem box21995_14_gram416_run0_eq : (box21995_14_gram415_left.bind (run row21995Orientation.signs 32 0xb1a771a4a174a164749197819741b721a6b0b69074ba71baa197a097a164a06461b260b2b732a6b091b0b690b46094608130b7207120b310321097b8a087738598b385b380b390838053a8b2a0b260b27052b73275327132b351b251b0517321325021505310)) = box21995_14_gram416_run0 := by decide +kernel

private def box21995_14_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram416_run0.bind (run row21995Orientation.signs 19 0xb1a771a4a174a164749197819741b721a6b0b69074ba71baa197a097a164a06461b260b2b732))).map Grid.toRows)
private def box21995_14_gram416_run32 : Option (Grid 12) := box21995_14_gram416_run32Rows.map Grid.ofRows
private theorem box21995_14_gram416_run32_eq : (box21995_14_gram416_run0.bind (run row21995Orientation.signs 19 0xb1a771a4a174a164749197819741b721a6b0b69074ba71baa197a097a164a06461b260b2b732)) = box21995_14_gram416_run32 := by decide +kernel

private theorem box21995_14_gram416_run : box21995_14_gram415_left.bind (run row21995Orientation.signs 51 0xb1a771a4a174a164749197819741b721a6b0b69074ba71baa197a097a164a06461b260b2b732a6b091b0b690b46094608130b7207120b310321097b8a087738598b385b380b390838053a8b2a0b260b27052b73275327132b351b251b0517321325021505310) = box21995_14_gram416_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0xb1a771a4a174a164749197819741b721a6b0b69074ba71baa197a097a164a06461b260b2b732a6b091b0b690b46094608130b7207120b310321097b8a087738598b385b380b390838053a8b2a0b260b27052b73275327132b351b251b0517321325021505310 box21995_14_gram416_run0_eq (box21995_14_gram416_run32_eq)

def box21995_14_gram416 : Tree 12 := .close 51 0xb1a771a4a174a164749197819741b721a6b0b69074ba71baa197a097a164a06461b260b2b732a6b091b0b690b46094608130b7207120b310321097b8a087738598b385b380b390838053a8b2a0b260b27052b73275327132b351b251b0517321325021505310
private theorem box21995_14_gram416_checked : box21995_14_gram416.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram415_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram416_run (by decide +kernel)

private def box21995_14_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram415_right.bind (run row21995Orientation.signs 32 0xb0a7a097a0b670b6a0b4b7a4a674764242b1769174919781b4719741b721a6b091b0b690b460946074ba71baa197a097a194a164a0649083815361b260b2b732813240919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b270527532713240b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram417_run0 : Option (Grid 12) := box21995_14_gram417_run0Rows.map Grid.ofRows
private theorem box21995_14_gram417_run0_eq : (box21995_14_gram415_right.bind (run row21995Orientation.signs 32 0xb0a7a097a0b670b6a0b4b7a4a674764242b1769174919781b4719741b721a6b091b0b690b460946074ba71baa197a097a194a164a0649083815361b260b2b732813240919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b270527532713240b1b351b251b051325021505310)) = box21995_14_gram417_run0 := by decide +kernel

private def box21995_14_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram417_run0.bind (run row21995Orientation.signs 32 0xb0a7a097a0b670b6a0b4b7a4a674764242b1769174919781b4719741b721a6b091b0b690b460946074ba71baa197a097a194a164a0649083815361b260b2b732813240919781))).map Grid.toRows)
private def box21995_14_gram417_run32 : Option (Grid 12) := box21995_14_gram417_run32Rows.map Grid.ofRows
private theorem box21995_14_gram417_run32_eq : (box21995_14_gram417_run0.bind (run row21995Orientation.signs 32 0xb0a7a097a0b670b6a0b4b7a4a674764242b1769174919781b4719741b721a6b091b0b690b460946074ba71baa197a097a194a164a0649083815361b260b2b732813240919781)) = box21995_14_gram417_run32 := by decide +kernel

private def box21995_14_gram417_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram417_run32.bind (run row21995Orientation.signs 3 0xb0a7a097a0b6))).map Grid.toRows)
private def box21995_14_gram417_run64 : Option (Grid 12) := box21995_14_gram417_run64Rows.map Grid.ofRows
private theorem box21995_14_gram417_run64_eq : (box21995_14_gram417_run32.bind (run row21995Orientation.signs 3 0xb0a7a097a0b6)) = box21995_14_gram417_run64 := by decide +kernel

private theorem box21995_14_gram417_run : box21995_14_gram415_right.bind (run row21995Orientation.signs 67 0xb0a7a097a0b670b6a0b4b7a4a674764242b1769174919781b4719741b721a6b091b0b690b460946074ba71baa197a097a194a164a0649083815361b260b2b732813240919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b270527532713240b1b351b251b051325021505310) = box21995_14_gram417_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0xb0a7a097a0b670b6a0b4b7a4a674764242b1769174919781b4719741b721a6b091b0b690b460946074ba71baa197a097a194a164a0649083815361b260b2b732813240919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b270527532713240b1b351b251b051325021505310 box21995_14_gram417_run0_eq (run_from_eq row21995Orientation.signs 32 3 0xb0a7a097a0b670b6a0b4b7a4a674764242b1769174919781b4719741b721a6b091b0b690b460946074ba71baa197a097a194a164a0649083815361b260b2b732813240919781 box21995_14_gram417_run32_eq (box21995_14_gram417_run64_eq))

def box21995_14_gram417 : Tree 12 := .close 67 0xb0a7a097a0b670b6a0b4b7a4a674764242b1769174919781b4719741b721a6b091b0b690b460946074ba71baa197a097a194a164a0649083815361b260b2b732813240919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b270527532713240b1b351b251b051325021505310
private theorem box21995_14_gram417_checked : box21995_14_gram417.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram415_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram417_run (by decide +kernel)

def box21995_14_gram415 : Tree 12 := .split 18 0xb690b46060b2b69060b2b69060b2b690908360b2738598b382b380b3b690b310b251b051 0 5 (185160406736977) box21995_14_gram416 box21995_14_gram417
private theorem box21995_14_gram415_checked : box21995_14_gram415.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram411_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram415_run box21995_14_gram415_left_eq box21995_14_gram415_right_eq box21995_14_gram416_checked box21995_14_gram417_checked

def box21995_14_gram411 : Tree 12 := .split 10 0x7532703271203210738580537032325021505310 1 11 (117983386924424) box21995_14_gram412 box21995_14_gram415
private theorem box21995_14_gram411_checked : box21995_14_gram411.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram403_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram411_run box21995_14_gram411_left_eq box21995_14_gram411_right_eq box21995_14_gram412_checked box21995_14_gram415_checked

def box21995_14_gram403 : Tree 12 := .split 2 0x98b3b351 0 5 (182474960625252) box21995_14_gram404 box21995_14_gram411
theorem box21995_14_gram403_checked : box21995_14_gram403.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram402_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram403_run box21995_14_gram403_left_eq box21995_14_gram403_right_eq box21995_14_gram404_checked box21995_14_gram411_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
