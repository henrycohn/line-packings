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
private theorem box21995_14_gram262_run : box21995_14_gram246_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram246_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram246_right

private def box21995_14_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram246_right 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram262_left : Option (Grid 12) := box21995_14_gram262_leftRows.map Grid.ofRows
private theorem box21995_14_gram262_left_eq : splitChild? row21995Orientation.signs box21995_14_gram246_right 0 0 0 5 (182474960625252) false = box21995_14_gram262_left := by decide +kernel

private def box21995_14_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram246_right 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram262_right : Option (Grid 12) := box21995_14_gram262_rightRows.map Grid.ofRows
private theorem box21995_14_gram262_right_eq : splitChild? row21995Orientation.signs box21995_14_gram246_right 0 0 0 5 (182474960625252) true = box21995_14_gram262_right := by decide +kernel

private def box21995_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram262_left.bind (run row21995Orientation.signs 8 0x70327120321080537032325021505310))).map Grid.toRows)
private def box21995_14_gram263_run0 : Option (Grid 12) := box21995_14_gram263_run0Rows.map Grid.ofRows
private theorem box21995_14_gram263_run0_eq : (box21995_14_gram262_left.bind (run row21995Orientation.signs 8 0x70327120321080537032325021505310)) = box21995_14_gram263_run0 := by decide +kernel

private theorem box21995_14_gram263_run : box21995_14_gram262_left.bind (run row21995Orientation.signs 8 0x70327120321080537032325021505310) = box21995_14_gram263_run0 :=
  box21995_14_gram263_run0_eq

private def box21995_14_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram263_run0 0 0 1 11 (112577021793169) false).map Grid.toRows)
private def box21995_14_gram263_left : Option (Grid 12) := box21995_14_gram263_leftRows.map Grid.ofRows
private theorem box21995_14_gram263_left_eq : splitChild? row21995Orientation.signs box21995_14_gram263_run0 0 0 1 11 (112577021793169) false = box21995_14_gram263_left := by decide +kernel

private def box21995_14_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram263_run0 0 0 1 11 (112577021793169) true).map Grid.toRows)
private def box21995_14_gram263_right : Option (Grid 12) := box21995_14_gram263_rightRows.map Grid.ofRows
private theorem box21995_14_gram263_right_eq : splitChild? row21995Orientation.signs box21995_14_gram263_run0 0 0 1 11 (112577021793169) true = box21995_14_gram263_right := by decide +kernel

private def box21995_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram263_left.bind (run row21995Orientation.signs 21 0x73857532b690738560b2b69060b2b690908360b27532b690738598b382b380b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram264_run0 : Option (Grid 12) := box21995_14_gram264_run0Rows.map Grid.ofRows
private theorem box21995_14_gram264_run0_eq : (box21995_14_gram263_left.bind (run row21995Orientation.signs 21 0x73857532b690738560b2b69060b2b690908360b27532b690738598b382b380b360b2b690b310b251b051)) = box21995_14_gram264_run0 := by decide +kernel

private theorem box21995_14_gram264_run : box21995_14_gram263_left.bind (run row21995Orientation.signs 21 0x73857532b690738560b2b69060b2b690908360b27532b690738598b382b380b360b2b690b310b251b051) = box21995_14_gram264_run0 :=
  box21995_14_gram264_run0_eq

private def box21995_14_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram264_run0 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram264_left : Option (Grid 12) := box21995_14_gram264_leftRows.map Grid.ofRows
private theorem box21995_14_gram264_left_eq : splitChild? row21995Orientation.signs box21995_14_gram264_run0 0 0 0 5 (179789514513526) false = box21995_14_gram264_left := by decide +kernel

private def box21995_14_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram264_run0 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram264_right : Option (Grid 12) := box21995_14_gram264_rightRows.map Grid.ofRows
private theorem box21995_14_gram264_right_eq : splitChild? row21995Orientation.signs box21995_14_gram264_run0 0 0 0 5 (179789514513526) true = box21995_14_gram264_right := by decide +kernel

private def box21995_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram264_left.bind (run row21995Orientation.signs 32 0x71a4a174a16474b1b781b471b721a6b0b46074ba71baa187a087a164a8b261b260b2a2b1a0b140b17051b721a6b0b690b46071baa187a087a164a06482b380b3a8b261b260b27052b7327532a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram265_run0 : Option (Grid 12) := box21995_14_gram265_run0Rows.map Grid.ofRows
private theorem box21995_14_gram265_run0_eq : (box21995_14_gram264_left.bind (run row21995Orientation.signs 32 0x71a4a174a16474b1b781b471b721a6b0b46074ba71baa187a087a164a8b261b260b2a2b1a0b140b17051b721a6b0b690b46071baa187a087a164a06482b380b3a8b261b260b27052b7327532a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310)) = box21995_14_gram265_run0 := by decide +kernel

private def box21995_14_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram265_run0.bind (run row21995Orientation.signs 31 0x71a4a174a16474b1b781b471b721a6b0b46074ba71baa187a087a164a8b261b260b2a2b1a0b140b17051b721a6b0b690b46071baa187a087a164a06482b3))).map Grid.toRows)
private def box21995_14_gram265_run32 : Option (Grid 12) := box21995_14_gram265_run32Rows.map Grid.ofRows
private theorem box21995_14_gram265_run32_eq : (box21995_14_gram265_run0.bind (run row21995Orientation.signs 31 0x71a4a174a16474b1b781b471b721a6b0b46074ba71baa187a087a164a8b261b260b2a2b1a0b140b17051b721a6b0b690b46071baa187a087a164a06482b3)) = box21995_14_gram265_run32 := by decide +kernel

private theorem box21995_14_gram265_run : box21995_14_gram264_left.bind (run row21995Orientation.signs 63 0x71a4a174a16474b1b781b471b721a6b0b46074ba71baa187a087a164a8b261b260b2a2b1a0b140b17051b721a6b0b690b46071baa187a087a164a06482b380b3a8b261b260b27052b7327532a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310) = box21995_14_gram265_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0x71a4a174a16474b1b781b471b721a6b0b46074ba71baa187a087a164a8b261b260b2a2b1a0b140b17051b721a6b0b690b46071baa187a087a164a06482b380b3a8b261b260b27052b7327532a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310 box21995_14_gram265_run0_eq (box21995_14_gram265_run32_eq)

def box21995_14_gram265 : Tree 12 := .close 63 0x71a4a174a16474b1b781b471b721a6b0b46074ba71baa187a087a164a8b261b260b2a2b1a0b140b17051b721a6b0b690b46071baa187a087a164a06482b380b3a8b261b260b27052b7327532a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310
private theorem box21995_14_gram265_checked : box21995_14_gram265.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram264_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram265_run (by decide +kernel)

private def box21995_14_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram264_right.bind (run row21995Orientation.signs 32 0xb173b753b38275327132b781537182713271732171ba73b8a16461b275328132b7818271b721a6b0b69071baa0877385a164a06485b382b380b39083a8b261b260b27052b73275328132a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram266_run0 : Option (Grid 12) := box21995_14_gram266_run0Rows.map Grid.ofRows
private theorem box21995_14_gram266_run0_eq : (box21995_14_gram264_right.bind (run row21995Orientation.signs 32 0xb173b753b38275327132b781537182713271732171ba73b8a16461b275328132b7818271b721a6b0b69071baa0877385a164a06485b382b380b39083a8b261b260b27052b73275328132a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310)) = box21995_14_gram266_run0 := by decide +kernel

private def box21995_14_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram266_run0.bind (run row21995Orientation.signs 30 0xb173b753b38275327132b781537182713271732171ba73b8a16461b275328132b7818271b721a6b0b69071baa0877385a164a06485b382b380b39083))).map Grid.toRows)
private def box21995_14_gram266_run32 : Option (Grid 12) := box21995_14_gram266_run32Rows.map Grid.ofRows
private theorem box21995_14_gram266_run32_eq : (box21995_14_gram266_run0.bind (run row21995Orientation.signs 30 0xb173b753b38275327132b781537182713271732171ba73b8a16461b275328132b7818271b721a6b0b69071baa0877385a164a06485b382b380b39083)) = box21995_14_gram266_run32 := by decide +kernel

private theorem box21995_14_gram266_run : box21995_14_gram264_right.bind (run row21995Orientation.signs 62 0xb173b753b38275327132b781537182713271732171ba73b8a16461b275328132b7818271b721a6b0b69071baa0877385a164a06485b382b380b39083a8b261b260b27052b73275328132a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310) = box21995_14_gram266_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0xb173b753b38275327132b781537182713271732171ba73b8a16461b275328132b7818271b721a6b0b69071baa0877385a164a06485b382b380b39083a8b261b260b27052b73275328132a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310 box21995_14_gram266_run0_eq (box21995_14_gram266_run32_eq)

def box21995_14_gram266 : Tree 12 := .close 62 0xb173b753b38275327132b781537182713271732171ba73b8a16461b275328132b7818271b721a6b0b69071baa0877385a164a06485b382b380b39083a8b261b260b27052b73275328132a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310
private theorem box21995_14_gram266_checked : box21995_14_gram266.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram264_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram266_run (by decide +kernel)

def box21995_14_gram264 : Tree 12 := .split 21 0x73857532b690738560b2b69060b2b690908360b27532b690738598b382b380b360b2b690b310b251b051 0 5 (179789514513526) box21995_14_gram265 box21995_14_gram266
private theorem box21995_14_gram264_checked : box21995_14_gram264.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram263_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram264_run box21995_14_gram264_left_eq box21995_14_gram264_right_eq box21995_14_gram265_checked box21995_14_gram266_checked

private def box21995_14_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram263_right.bind (run row21995Orientation.signs 19 0xb690738560b27532b6907385908360b27532b690738598b382b380b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram267_run0 : Option (Grid 12) := box21995_14_gram267_run0Rows.map Grid.ofRows
private theorem box21995_14_gram267_run0_eq : (box21995_14_gram263_right.bind (run row21995Orientation.signs 19 0xb690738560b27532b6907385908360b27532b690738598b382b380b360b2b690b310b251b051)) = box21995_14_gram267_run0 := by decide +kernel

private theorem box21995_14_gram267_run : box21995_14_gram263_right.bind (run row21995Orientation.signs 19 0xb690738560b27532b6907385908360b27532b690738598b382b380b360b2b690b310b251b051) = box21995_14_gram267_run0 :=
  box21995_14_gram267_run0_eq

private def box21995_14_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram267_run0 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram267_left : Option (Grid 12) := box21995_14_gram267_leftRows.map Grid.ofRows
private theorem box21995_14_gram267_left_eq : splitChild? row21995Orientation.signs box21995_14_gram267_run0 0 0 0 5 (179789514513526) false = box21995_14_gram267_left := by decide +kernel

private def box21995_14_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram267_run0 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram267_right : Option (Grid 12) := box21995_14_gram267_rightRows.map Grid.ofRows
private theorem box21995_14_gram267_right_eq : splitChild? row21995Orientation.signs box21995_14_gram267_run0 0 0 0 5 (179789514513526) true = box21995_14_gram267_right := by decide +kernel

private def box21995_14_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram267_left.bind (run row21995Orientation.signs 32 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a16461b260b240b1b781b721a6b0b690b46071baa197a087a164a06498b380b39083a8b261b260b27052b732753281327132a6b091b0b690b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram268_run0 : Option (Grid 12) := box21995_14_gram268_run0Rows.map Grid.ofRows
private theorem box21995_14_gram268_run0_eq : (box21995_14_gram267_left.bind (run row21995Orientation.signs 32 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a16461b260b240b1b781b721a6b0b690b46071baa197a087a164a06498b380b39083a8b261b260b27052b732753281327132a6b091b0b690b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532b351b251b0517321325021505310)) = box21995_14_gram268_run0 := by decide +kernel

private def box21995_14_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram268_run0.bind (run row21995Orientation.signs 32 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a16461b260b240b1b781b721a6b0b690b46071baa197a087a164a06498b380b39083a8b261b260b27052b7327532))).map Grid.toRows)
private def box21995_14_gram268_run32 : Option (Grid 12) := box21995_14_gram268_run32Rows.map Grid.ofRows
private theorem box21995_14_gram268_run32_eq : (box21995_14_gram268_run0.bind (run row21995Orientation.signs 32 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a16461b260b240b1b781b721a6b0b690b46071baa197a087a164a06498b380b39083a8b261b260b27052b7327532)) = box21995_14_gram268_run32 := by decide +kernel

private def box21995_14_gram268_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram268_run32.bind (run row21995Orientation.signs 4 0x9264928342b1b471))).map Grid.toRows)
private def box21995_14_gram268_run64 : Option (Grid 12) := box21995_14_gram268_run64Rows.map Grid.ofRows
private theorem box21995_14_gram268_run64_eq : (box21995_14_gram268_run32.bind (run row21995Orientation.signs 4 0x9264928342b1b471)) = box21995_14_gram268_run64 := by decide +kernel

private theorem box21995_14_gram268_run : box21995_14_gram267_left.bind (run row21995Orientation.signs 68 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a16461b260b240b1b781b721a6b0b690b46071baa197a087a164a06498b380b39083a8b261b260b27052b732753281327132a6b091b0b690b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532b351b251b0517321325021505310) = box21995_14_gram268_run64 :=
  run_from_eq row21995Orientation.signs 32 36 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a16461b260b240b1b781b721a6b0b690b46071baa197a087a164a06498b380b39083a8b261b260b27052b732753281327132a6b091b0b690b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532b351b251b0517321325021505310 box21995_14_gram268_run0_eq (run_from_eq row21995Orientation.signs 32 4 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a16461b260b240b1b781b721a6b0b690b46071baa197a087a164a06498b380b39083a8b261b260b27052b7327532 box21995_14_gram268_run32_eq (box21995_14_gram268_run64_eq))

def box21995_14_gram268 : Tree 12 := .close 68 0x9264928342b1b47194718271b72191b0b460946074ba71ba97b8a16461b260b240b1b781b721a6b0b690b46071baa197a087a164a06498b380b39083a8b261b260b27052b732753281327132a6b091b0b690b7207120b310321097b8a087738598b385b382b380b3908382538053a8b2a0b260b27052b7327532b351b251b0517321325021505310
private theorem box21995_14_gram268_checked : box21995_14_gram268.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram267_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram268_run (by decide +kernel)

private def box21995_14_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram267_right.bind (run row21995Orientation.signs 32 0x9761764174ba71ba97b8a164764242b17491b7819781b471b721a6b0b690b46074ba71baa197a164a06461b260b2b73274919781a6b091b061b0b690b4609460b7207120b310321097b8a087738585b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram269_run0 : Option (Grid 12) := box21995_14_gram269_run0Rows.map Grid.ofRows
private theorem box21995_14_gram269_run0_eq : (box21995_14_gram267_right.bind (run row21995Orientation.signs 32 0x9761764174ba71ba97b8a164764242b17491b7819781b471b721a6b0b690b46074ba71baa197a164a06461b260b2b73274919781a6b091b061b0b690b4609460b7207120b310321097b8a087738585b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310)) = box21995_14_gram269_run0 := by decide +kernel

private def box21995_14_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram269_run0.bind (run row21995Orientation.signs 24 0x9761764174ba71ba97b8a164764242b17491b7819781b471b721a6b0b690b46074ba71baa197a164a06461b260b2b732))).map Grid.toRows)
private def box21995_14_gram269_run32 : Option (Grid 12) := box21995_14_gram269_run32Rows.map Grid.ofRows
private theorem box21995_14_gram269_run32_eq : (box21995_14_gram269_run0.bind (run row21995Orientation.signs 24 0x9761764174ba71ba97b8a164764242b17491b7819781b471b721a6b0b690b46074ba71baa197a164a06461b260b2b732)) = box21995_14_gram269_run32 := by decide +kernel

private theorem box21995_14_gram269_run : box21995_14_gram267_right.bind (run row21995Orientation.signs 56 0x9761764174ba71ba97b8a164764242b17491b7819781b471b721a6b0b690b46074ba71baa197a164a06461b260b2b73274919781a6b091b061b0b690b4609460b7207120b310321097b8a087738585b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310) = box21995_14_gram269_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x9761764174ba71ba97b8a164764242b17491b7819781b471b721a6b0b690b46074ba71baa197a164a06461b260b2b73274919781a6b091b061b0b690b4609460b7207120b310321097b8a087738585b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310 box21995_14_gram269_run0_eq (box21995_14_gram269_run32_eq)

def box21995_14_gram269 : Tree 12 := .close 56 0x9761764174ba71ba97b8a164764242b17491b7819781b471b721a6b0b690b46074ba71baa197a164a06461b260b2b73274919781a6b091b061b0b690b4609460b7207120b310321097b8a087738585b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310
private theorem box21995_14_gram269_checked : box21995_14_gram269.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram267_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram269_run (by decide +kernel)

def box21995_14_gram267 : Tree 12 := .split 19 0xb690738560b27532b6907385908360b27532b690738598b382b380b360b2b690b310b251b051 0 5 (179789514513526) box21995_14_gram268 box21995_14_gram269
private theorem box21995_14_gram267_checked : box21995_14_gram267.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram263_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram267_run box21995_14_gram267_left_eq box21995_14_gram267_right_eq box21995_14_gram268_checked box21995_14_gram269_checked

def box21995_14_gram263 : Tree 12 := .split 8 0x70327120321080537032325021505310 1 11 (112577021793169) box21995_14_gram264 box21995_14_gram267
private theorem box21995_14_gram263_checked : box21995_14_gram263.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram262_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram263_run box21995_14_gram263_left_eq box21995_14_gram263_right_eq box21995_14_gram264_checked box21995_14_gram267_checked

private def box21995_14_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram262_right.bind (run row21995Orientation.signs 5 0x70323210805321505310))).map Grid.toRows)
private def box21995_14_gram270_run0 : Option (Grid 12) := box21995_14_gram270_run0Rows.map Grid.ofRows
private theorem box21995_14_gram270_run0_eq : (box21995_14_gram262_right.bind (run row21995Orientation.signs 5 0x70323210805321505310)) = box21995_14_gram270_run0 := by decide +kernel

private theorem box21995_14_gram270_run : box21995_14_gram262_right.bind (run row21995Orientation.signs 5 0x70323210805321505310) = box21995_14_gram270_run0 :=
  box21995_14_gram270_run0_eq

private def box21995_14_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram270_run0 0 0 1 11 (112577021793169) false).map Grid.toRows)
private def box21995_14_gram270_left : Option (Grid 12) := box21995_14_gram270_leftRows.map Grid.ofRows
private theorem box21995_14_gram270_left_eq : splitChild? row21995Orientation.signs box21995_14_gram270_run0 0 0 1 11 (112577021793169) false = box21995_14_gram270_left := by decide +kernel

private def box21995_14_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram270_run0 0 0 1 11 (112577021793169) true).map Grid.toRows)
private def box21995_14_gram270_right : Option (Grid 12) := box21995_14_gram270_rightRows.map Grid.ofRows
private theorem box21995_14_gram270_right_eq : splitChild? row21995Orientation.signs box21995_14_gram270_run0 0 0 1 11 (112577021793169) true = box21995_14_gram270_right := by decide +kernel

private def box21995_14_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram270_left.bind (run row21995Orientation.signs 14 0xb69060b2b69060b2b690908360b2b690738598b382b3b351b251b051))).map Grid.toRows)
private def box21995_14_gram271_run0 : Option (Grid 12) := box21995_14_gram271_run0Rows.map Grid.ofRows
private theorem box21995_14_gram271_run0_eq : (box21995_14_gram270_left.bind (run row21995Orientation.signs 14 0xb69060b2b69060b2b690908360b2b690738598b382b3b351b251b051)) = box21995_14_gram271_run0 := by decide +kernel

private theorem box21995_14_gram271_run : box21995_14_gram270_left.bind (run row21995Orientation.signs 14 0xb69060b2b69060b2b690908360b2b690738598b382b3b351b251b051) = box21995_14_gram271_run0 :=
  box21995_14_gram271_run0_eq

private def box21995_14_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram271_run0 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram271_left : Option (Grid 12) := box21995_14_gram271_leftRows.map Grid.ofRows
private theorem box21995_14_gram271_left_eq : splitChild? row21995Orientation.signs box21995_14_gram271_run0 0 0 0 5 (185160406736977) false = box21995_14_gram271_left := by decide +kernel

private def box21995_14_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram271_run0 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram271_right : Option (Grid 12) := box21995_14_gram271_rightRows.map Grid.ofRows
private theorem box21995_14_gram271_right_eq : splitChild? row21995Orientation.signs box21995_14_gram271_run0 0 0 0 5 (185160406736977) true = box21995_14_gram271_right := by decide +kernel

private def box21995_14_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram271_left.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b2b76276527052b732753240b1a6b0b690b4607120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram272_run0 : Option (Grid 12) := box21995_14_gram272_run0Rows.map Grid.ofRows
private theorem box21995_14_gram272_run0_eq : (box21995_14_gram271_left.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b2b76276527052b732753240b1a6b0b690b4607120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram272_run0 := by decide +kernel

private def box21995_14_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram272_run0.bind (run row21995Orientation.signs 14 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b2))).map Grid.toRows)
private def box21995_14_gram272_run32 : Option (Grid 12) := box21995_14_gram272_run32Rows.map Grid.ofRows
private theorem box21995_14_gram272_run32_eq : (box21995_14_gram272_run0.bind (run row21995Orientation.signs 14 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b2)) = box21995_14_gram272_run32 := by decide +kernel

private theorem box21995_14_gram272_run : box21995_14_gram271_left.bind (run row21995Orientation.signs 46 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b2b76276527052b732753240b1a6b0b690b4607120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram272_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b2b76276527052b732753240b1a6b0b690b4607120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310 box21995_14_gram272_run0_eq (box21995_14_gram272_run32_eq)

def box21995_14_gram272 : Tree 12 := .close 46 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b2b76276527052b732753240b1a6b0b690b4607120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram272_checked : box21995_14_gram272.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram271_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram272_run (by decide +kernel)

private def box21995_14_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram271_right.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b240b1a6b0b690b460b7207120b310a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram273_run0 : Option (Grid 12) := box21995_14_gram273_run0Rows.map Grid.ofRows
private theorem box21995_14_gram273_run0_eq : (box21995_14_gram271_right.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b240b1a6b0b690b460b7207120b310a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram273_run0 := by decide +kernel

private def box21995_14_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram273_run0.bind (run row21995Orientation.signs 6 0xb1a7a187a16461b2b721a6b0))).map Grid.toRows)
private def box21995_14_gram273_run32 : Option (Grid 12) := box21995_14_gram273_run32Rows.map Grid.ofRows
private theorem box21995_14_gram273_run32_eq : (box21995_14_gram273_run0.bind (run row21995Orientation.signs 6 0xb1a7a187a16461b2b721a6b0)) = box21995_14_gram273_run32 := by decide +kernel

private theorem box21995_14_gram273_run : box21995_14_gram271_right.bind (run row21995Orientation.signs 38 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b240b1a6b0b690b460b7207120b310a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram273_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b240b1a6b0b690b460b7207120b310a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram273_run0_eq (box21995_14_gram273_run32_eq)

def box21995_14_gram273 : Tree 12 := .close 38 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b240b1a6b0b690b460b7207120b310a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram273_checked : box21995_14_gram273.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram271_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram273_run (by decide +kernel)

def box21995_14_gram271 : Tree 12 := .split 14 0xb69060b2b69060b2b690908360b2b690738598b382b3b351b251b051 0 5 (185160406736977) box21995_14_gram272 box21995_14_gram273
private theorem box21995_14_gram271_checked : box21995_14_gram271.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram270_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram271_run box21995_14_gram271_left_eq box21995_14_gram271_right_eq box21995_14_gram272_checked box21995_14_gram273_checked

private def box21995_14_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram270_right.bind (run row21995Orientation.signs 12 0xb690908360b2b690738598b382b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram274_run0 : Option (Grid 12) := box21995_14_gram274_run0Rows.map Grid.ofRows
private theorem box21995_14_gram274_run0_eq : (box21995_14_gram270_right.bind (run row21995Orientation.signs 12 0xb690908360b2b690738598b382b360b2b690b310b251b051)) = box21995_14_gram274_run0 := by decide +kernel

private theorem box21995_14_gram274_run : box21995_14_gram270_right.bind (run row21995Orientation.signs 12 0xb690908360b2b690738598b382b360b2b690b310b251b051) = box21995_14_gram274_run0 :=
  box21995_14_gram274_run0_eq

private def box21995_14_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram274_run0 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram274_left : Option (Grid 12) := box21995_14_gram274_leftRows.map Grid.ofRows
private theorem box21995_14_gram274_left_eq : splitChild? row21995Orientation.signs box21995_14_gram274_run0 0 0 0 5 (185160406736977) false = box21995_14_gram274_left := by decide +kernel

private def box21995_14_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram274_run0 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram274_right : Option (Grid 12) := box21995_14_gram274_rightRows.map Grid.ofRows
private theorem box21995_14_gram274_right_eq : splitChild? row21995Orientation.signs box21995_14_gram274_run0 0 0 0 5 (185160406736977) true = box21995_14_gram274_right := by decide +kernel

private def box21995_14_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram274_left.bind (run row21995Orientation.signs 32 0xb1a7a187a164b783a8b261b281328271b7217321a6b0b69071baa187a0877385a164a06485b382b380b3a8b261b260b27052b732753240b1a6b0b690b460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram275_run0 : Option (Grid 12) := box21995_14_gram275_run0Rows.map Grid.ofRows
private theorem box21995_14_gram275_run0_eq : (box21995_14_gram274_left.bind (run row21995Orientation.signs 32 0xb1a7a187a164b783a8b261b281328271b7217321a6b0b69071baa187a0877385a164a06485b382b380b3a8b261b260b27052b732753240b1a6b0b690b460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram275_run0 := by decide +kernel

private def box21995_14_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram275_run0.bind (run row21995Orientation.signs 21 0xb1a7a187a164b783a8b261b281328271b7217321a6b0b69071baa187a0877385a164a06485b382b380b3))).map Grid.toRows)
private def box21995_14_gram275_run32 : Option (Grid 12) := box21995_14_gram275_run32Rows.map Grid.ofRows
private theorem box21995_14_gram275_run32_eq : (box21995_14_gram275_run0.bind (run row21995Orientation.signs 21 0xb1a7a187a164b783a8b261b281328271b7217321a6b0b69071baa187a0877385a164a06485b382b380b3)) = box21995_14_gram275_run32 := by decide +kernel

private theorem box21995_14_gram275_run : box21995_14_gram274_left.bind (run row21995Orientation.signs 53 0xb1a7a187a164b783a8b261b281328271b7217321a6b0b69071baa187a0877385a164a06485b382b380b3a8b261b260b27052b732753240b1a6b0b690b460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram275_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0xb1a7a187a164b783a8b261b281328271b7217321a6b0b69071baa187a0877385a164a06485b382b380b3a8b261b260b27052b732753240b1a6b0b690b460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram275_run0_eq (box21995_14_gram275_run32_eq)

def box21995_14_gram275 : Tree 12 := .close 53 0xb1a7a187a164b783a8b261b281328271b7217321a6b0b69071baa187a0877385a164a06485b382b380b3a8b261b260b27052b732753240b1a6b0b690b460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram275_checked : box21995_14_gram275.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram274_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram275_run (by decide +kernel)

private def box21995_14_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram274_right.bind (run row21995Orientation.signs 32 0xb1a7a187a164b781b721a6b0b69071baa087a164a064a8b261b260b27052b7327532a6b0b690b72071203210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram276_run0 : Option (Grid 12) := box21995_14_gram276_run0Rows.map Grid.ofRows
private theorem box21995_14_gram276_run0_eq : (box21995_14_gram274_right.bind (run row21995Orientation.signs 32 0xb1a7a187a164b781b721a6b0b69071baa087a164a064a8b261b260b27052b7327532a6b0b690b72071203210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram276_run0 := by decide +kernel

private def box21995_14_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram276_run0.bind (run row21995Orientation.signs 8 0xb1a7a187a164b781b721a6b0b69071ba))).map Grid.toRows)
private def box21995_14_gram276_run32 : Option (Grid 12) := box21995_14_gram276_run32Rows.map Grid.ofRows
private theorem box21995_14_gram276_run32_eq : (box21995_14_gram276_run0.bind (run row21995Orientation.signs 8 0xb1a7a187a164b781b721a6b0b69071ba)) = box21995_14_gram276_run32 := by decide +kernel

private theorem box21995_14_gram276_run : box21995_14_gram274_right.bind (run row21995Orientation.signs 40 0xb1a7a187a164b781b721a6b0b69071baa087a164a064a8b261b260b27052b7327532a6b0b690b72071203210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram276_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xb1a7a187a164b781b721a6b0b69071baa087a164a064a8b261b260b27052b7327532a6b0b690b72071203210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram276_run0_eq (box21995_14_gram276_run32_eq)

def box21995_14_gram276 : Tree 12 := .close 40 0xb1a7a187a164b781b721a6b0b69071baa087a164a064a8b261b260b27052b7327532a6b0b690b72071203210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram276_checked : box21995_14_gram276.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram274_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram276_run (by decide +kernel)

def box21995_14_gram274 : Tree 12 := .split 12 0xb690908360b2b690738598b382b360b2b690b310b251b051 0 5 (185160406736977) box21995_14_gram275 box21995_14_gram276
private theorem box21995_14_gram274_checked : box21995_14_gram274.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram270_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram274_run box21995_14_gram274_left_eq box21995_14_gram274_right_eq box21995_14_gram275_checked box21995_14_gram276_checked

def box21995_14_gram270 : Tree 12 := .split 5 0x70323210805321505310 1 11 (112577021793169) box21995_14_gram271 box21995_14_gram274
private theorem box21995_14_gram270_checked : box21995_14_gram270.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram262_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram270_run box21995_14_gram270_left_eq box21995_14_gram270_right_eq box21995_14_gram271_checked box21995_14_gram274_checked

def box21995_14_gram262 : Tree 12 := .split 0 0x0 0 5 (182474960625252) box21995_14_gram263 box21995_14_gram270
theorem box21995_14_gram262_checked : box21995_14_gram262.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram246_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram262_run box21995_14_gram262_left_eq box21995_14_gram262_right_eq box21995_14_gram263_checked box21995_14_gram270_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
