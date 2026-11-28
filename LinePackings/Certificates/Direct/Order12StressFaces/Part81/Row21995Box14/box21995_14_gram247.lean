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
private def box21995_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram246_left.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_14_gram247_run0 : Option (Grid 12) := box21995_14_gram247_run0Rows.map Grid.ofRows
private theorem box21995_14_gram247_run0_eq : (box21995_14_gram246_left.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_14_gram247_run0 := by decide +kernel

private theorem box21995_14_gram247_run : box21995_14_gram246_left.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_14_gram247_run0 :=
  box21995_14_gram247_run0_eq

private def box21995_14_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram247_run0 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram247_left : Option (Grid 12) := box21995_14_gram247_leftRows.map Grid.ofRows
private theorem box21995_14_gram247_left_eq : splitChild? row21995Orientation.signs box21995_14_gram247_run0 0 0 0 5 (182474960625252) false = box21995_14_gram247_left := by decide +kernel

private def box21995_14_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram247_run0 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram247_right : Option (Grid 12) := box21995_14_gram247_rightRows.map Grid.ofRows
private theorem box21995_14_gram247_right_eq : splitChild? row21995Orientation.signs box21995_14_gram247_run0 0 0 0 5 (182474960625252) true = box21995_14_gram247_right := by decide +kernel

private def box21995_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram247_left.bind (run row21995Orientation.signs 8 0x70327120321080537032325021505310))).map Grid.toRows)
private def box21995_14_gram248_run0 : Option (Grid 12) := box21995_14_gram248_run0Rows.map Grid.ofRows
private theorem box21995_14_gram248_run0_eq : (box21995_14_gram247_left.bind (run row21995Orientation.signs 8 0x70327120321080537032325021505310)) = box21995_14_gram248_run0 := by decide +kernel

private theorem box21995_14_gram248_run : box21995_14_gram247_left.bind (run row21995Orientation.signs 8 0x70327120321080537032325021505310) = box21995_14_gram248_run0 :=
  box21995_14_gram248_run0_eq

private def box21995_14_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram248_run0 0 0 1 11 (107170656661913) false).map Grid.toRows)
private def box21995_14_gram248_left : Option (Grid 12) := box21995_14_gram248_leftRows.map Grid.ofRows
private theorem box21995_14_gram248_left_eq : splitChild? row21995Orientation.signs box21995_14_gram248_run0 0 0 1 11 (107170656661913) false = box21995_14_gram248_left := by decide +kernel

private def box21995_14_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram248_run0 0 0 1 11 (107170656661913) true).map Grid.toRows)
private def box21995_14_gram248_right : Option (Grid 12) := box21995_14_gram248_rightRows.map Grid.ofRows
private theorem box21995_14_gram248_right_eq : splitChild? row21995Orientation.signs box21995_14_gram248_run0 0 0 1 11 (107170656661913) true = box21995_14_gram248_right := by decide +kernel

private def box21995_14_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram248_left.bind (run row21995Orientation.signs 8 0x7385b69060b2b69082b3b351b251b051))).map Grid.toRows)
private def box21995_14_gram249_run0 : Option (Grid 12) := box21995_14_gram249_run0Rows.map Grid.ofRows
private theorem box21995_14_gram249_run0_eq : (box21995_14_gram248_left.bind (run row21995Orientation.signs 8 0x7385b69060b2b69082b3b351b251b051)) = box21995_14_gram249_run0 := by decide +kernel

private theorem box21995_14_gram249_run : box21995_14_gram248_left.bind (run row21995Orientation.signs 8 0x7385b69060b2b69082b3b351b251b051) = box21995_14_gram249_run0 :=
  box21995_14_gram249_run0_eq

private def box21995_14_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram249_run0 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram249_left : Option (Grid 12) := box21995_14_gram249_leftRows.map Grid.ofRows
private theorem box21995_14_gram249_left_eq : splitChild? row21995Orientation.signs box21995_14_gram249_run0 0 0 0 5 (179789514513526) false = box21995_14_gram249_left := by decide +kernel

private def box21995_14_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram249_run0 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram249_right : Option (Grid 12) := box21995_14_gram249_rightRows.map Grid.ofRows
private theorem box21995_14_gram249_right_eq : splitChild? row21995Orientation.signs box21995_14_gram249_run0 0 0 0 5 (179789514513526) true = box21995_14_gram249_right := by decide +kernel

private def box21995_14_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram249_left.bind (run row21995Orientation.signs 32 0x21a7a187a164a27361b2a3728132a2b182717321a6b0a3b0b69071baa187a0877385a1649083a8b261b260b27532a2b1a0b17051b721a6b0a1b0b69071baa0877385a16498b385b382b380b3a8b261b260b27052b7327532a6b0b6907120b3103210a187a087738585b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram250_run0 : Option (Grid 12) := box21995_14_gram250_run0Rows.map Grid.ofRows
private theorem box21995_14_gram250_run0_eq : (box21995_14_gram249_left.bind (run row21995Orientation.signs 32 0x21a7a187a164a27361b2a3728132a2b182717321a6b0a3b0b69071baa187a0877385a1649083a8b261b260b27532a2b1a0b17051b721a6b0a1b0b69071baa0877385a16498b385b382b380b3a8b261b260b27052b7327532a6b0b6907120b3103210a187a087738585b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310)) = box21995_14_gram250_run0 := by decide +kernel

private def box21995_14_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram250_run0.bind (run row21995Orientation.signs 32 0x21a7a187a164a27361b2a3728132a2b182717321a6b0a3b0b69071baa187a0877385a1649083a8b261b260b27532a2b1a0b17051b721a6b0a1b0b69071baa0877385a16498b385b382b380b3))).map Grid.toRows)
private def box21995_14_gram250_run32 : Option (Grid 12) := box21995_14_gram250_run32Rows.map Grid.ofRows
private theorem box21995_14_gram250_run32_eq : (box21995_14_gram250_run0.bind (run row21995Orientation.signs 32 0x21a7a187a164a27361b2a3728132a2b182717321a6b0a3b0b69071baa187a0877385a1649083a8b261b260b27532a2b1a0b17051b721a6b0a1b0b69071baa0877385a16498b385b382b380b3)) = box21995_14_gram250_run32 := by decide +kernel

private def box21995_14_gram250_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram250_run32.bind (run row21995Orientation.signs 6 0x21a7a187a164a27361b2a372))).map Grid.toRows)
private def box21995_14_gram250_run64 : Option (Grid 12) := box21995_14_gram250_run64Rows.map Grid.ofRows
private theorem box21995_14_gram250_run64_eq : (box21995_14_gram250_run32.bind (run row21995Orientation.signs 6 0x21a7a187a164a27361b2a372)) = box21995_14_gram250_run64 := by decide +kernel

private theorem box21995_14_gram250_run : box21995_14_gram249_left.bind (run row21995Orientation.signs 70 0x21a7a187a164a27361b2a3728132a2b182717321a6b0a3b0b69071baa187a0877385a1649083a8b261b260b27532a2b1a0b17051b721a6b0a1b0b69071baa0877385a16498b385b382b380b3a8b261b260b27052b7327532a6b0b6907120b3103210a187a087738585b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310) = box21995_14_gram250_run64 :=
  run_from_eq row21995Orientation.signs 32 38 0x21a7a187a164a27361b2a3728132a2b182717321a6b0a3b0b69071baa187a0877385a1649083a8b261b260b27532a2b1a0b17051b721a6b0a1b0b69071baa0877385a16498b385b382b380b3a8b261b260b27052b7327532a6b0b6907120b3103210a187a087738585b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310 box21995_14_gram250_run0_eq (run_from_eq row21995Orientation.signs 32 6 0x21a7a187a164a27361b2a3728132a2b182717321a6b0a3b0b69071baa187a0877385a1649083a8b261b260b27532a2b1a0b17051b721a6b0a1b0b69071baa0877385a16498b385b382b380b3 box21995_14_gram250_run32_eq (box21995_14_gram250_run64_eq))

def box21995_14_gram250 : Tree 12 := .close 70 0x21a7a187a164a27361b2a3728132a2b182717321a6b0a3b0b69071baa187a0877385a1649083a8b261b260b27532a2b1a0b17051b721a6b0a1b0b69071baa0877385a16498b385b382b380b3a8b261b260b27052b7327532a6b0b6907120b3103210a187a087738585b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310
private theorem box21995_14_gram250_checked : box21995_14_gram250.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram249_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram250_run (by decide +kernel)

private def box21995_14_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram249_right.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16461b2b721a6b0b690813071baa087a16482b380b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram251_run0 : Option (Grid 12) := box21995_14_gram251_run0Rows.map Grid.ofRows
private theorem box21995_14_gram251_run0_eq : (box21995_14_gram249_right.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16461b2b721a6b0b690813071baa087a16482b380b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310)) = box21995_14_gram251_run0 := by decide +kernel

private def box21995_14_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram251_run0.bind (run row21995Orientation.signs 20 0xb283b253b382827171baa16461b2b721a6b0b690813071baa087a16482b380b39083a8b261b260b2))).map Grid.toRows)
private def box21995_14_gram251_run32 : Option (Grid 12) := box21995_14_gram251_run32Rows.map Grid.ofRows
private theorem box21995_14_gram251_run32_eq : (box21995_14_gram251_run0.bind (run row21995Orientation.signs 20 0xb283b253b382827171baa16461b2b721a6b0b690813071baa087a16482b380b39083a8b261b260b2)) = box21995_14_gram251_run32 := by decide +kernel

private theorem box21995_14_gram251_run : box21995_14_gram249_right.bind (run row21995Orientation.signs 52 0xb283b253b382827171baa16461b2b721a6b0b690813071baa087a16482b380b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310) = box21995_14_gram251_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xb283b253b382827171baa16461b2b721a6b0b690813071baa087a16482b380b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310 box21995_14_gram251_run0_eq (box21995_14_gram251_run32_eq)

def box21995_14_gram251 : Tree 12 := .close 52 0xb283b253b382827171baa16461b2b721a6b0b690813071baa087a16482b380b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310
private theorem box21995_14_gram251_checked : box21995_14_gram251.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram249_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram251_run (by decide +kernel)

def box21995_14_gram249 : Tree 12 := .split 8 0x7385b69060b2b69082b3b351b251b051 0 5 (179789514513526) box21995_14_gram250 box21995_14_gram251
private theorem box21995_14_gram249_checked : box21995_14_gram249.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram248_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram249_run box21995_14_gram249_left_eq box21995_14_gram249_right_eq box21995_14_gram250_checked box21995_14_gram251_checked

private def box21995_14_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram248_right.bind (run row21995Orientation.signs 17 0xb69060b2b6907385908360b27532b690738598b382b380b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram252_run0 : Option (Grid 12) := box21995_14_gram252_run0Rows.map Grid.ofRows
private theorem box21995_14_gram252_run0_eq : (box21995_14_gram248_right.bind (run row21995Orientation.signs 17 0xb69060b2b6907385908360b27532b690738598b382b380b360b2b690b310b251b051)) = box21995_14_gram252_run0 := by decide +kernel

private theorem box21995_14_gram252_run : box21995_14_gram248_right.bind (run row21995Orientation.signs 17 0xb69060b2b6907385908360b27532b690738598b382b380b360b2b690b310b251b051) = box21995_14_gram252_run0 :=
  box21995_14_gram252_run0_eq

private def box21995_14_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram252_run0 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram252_left : Option (Grid 12) := box21995_14_gram252_leftRows.map Grid.ofRows
private theorem box21995_14_gram252_left_eq : splitChild? row21995Orientation.signs box21995_14_gram252_run0 0 0 0 5 (179789514513526) false = box21995_14_gram252_left := by decide +kernel

private def box21995_14_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram252_run0 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram252_right : Option (Grid 12) := box21995_14_gram252_rightRows.map Grid.ofRows
private theorem box21995_14_gram252_right_eq : splitChild? row21995Orientation.signs box21995_14_gram252_run0 0 0 0 5 (179789514513526) true = box21995_14_gram252_right := by decide +kernel

private def box21995_14_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram252_left.bind (run row21995Orientation.signs 32 0xa187a87571a4a174a164a854a5b385b3b3828472a372853275328132a5b184b174b154b1a2b142b1b781b47182717321a6b074ba71ba73b8a187a087a164a8b261b2a2b1a0b184917491b7819781b721a6b0a1b091b0b690b460946071baa087a164a06498b382b380b3a8b261b260b27052b73275328132a6b0b69071208410b3103210a187a087738585b382b380b3908382538053a8b2a0b260b2705275327132b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram253_run0 : Option (Grid 12) := box21995_14_gram253_run0Rows.map Grid.ofRows
private theorem box21995_14_gram253_run0_eq : (box21995_14_gram252_left.bind (run row21995Orientation.signs 32 0xa187a87571a4a174a164a854a5b385b3b3828472a372853275328132a5b184b174b154b1a2b142b1b781b47182717321a6b074ba71ba73b8a187a087a164a8b261b2a2b1a0b184917491b7819781b721a6b0a1b091b0b690b460946071baa087a164a06498b382b380b3a8b261b260b27052b73275328132a6b0b69071208410b3103210a187a087738585b382b380b3908382538053a8b2a0b260b2705275327132b351b251b0517321325021505310)) = box21995_14_gram253_run0 := by decide +kernel

private def box21995_14_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram253_run0.bind (run row21995Orientation.signs 32 0xa187a87571a4a174a164a854a5b385b3b3828472a372853275328132a5b184b174b154b1a2b142b1b781b47182717321a6b074ba71ba73b8a187a087a164a8b261b2a2b1a0b184917491b7819781b721a6b0a1b091b0b690b460946071baa087a164a06498b382b380b3a8b261b260b2))).map Grid.toRows)
private def box21995_14_gram253_run32 : Option (Grid 12) := box21995_14_gram253_run32Rows.map Grid.ofRows
private theorem box21995_14_gram253_run32_eq : (box21995_14_gram253_run0.bind (run row21995Orientation.signs 32 0xa187a87571a4a174a164a854a5b385b3b3828472a372853275328132a5b184b174b154b1a2b142b1b781b47182717321a6b074ba71ba73b8a187a087a164a8b261b2a2b1a0b184917491b7819781b721a6b0a1b091b0b690b460946071baa087a164a06498b382b380b3a8b261b260b2)) = box21995_14_gram253_run32 := by decide +kernel

private def box21995_14_gram253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram253_run32.bind (run row21995Orientation.signs 24 0xa187a87571a4a174a164a854a5b385b3b3828472a372853275328132a5b184b174b154b1a2b142b1b781b47182717321))).map Grid.toRows)
private def box21995_14_gram253_run64 : Option (Grid 12) := box21995_14_gram253_run64Rows.map Grid.ofRows
private theorem box21995_14_gram253_run64_eq : (box21995_14_gram253_run32.bind (run row21995Orientation.signs 24 0xa187a87571a4a174a164a854a5b385b3b3828472a372853275328132a5b184b174b154b1a2b142b1b781b47182717321)) = box21995_14_gram253_run64 := by decide +kernel

private theorem box21995_14_gram253_run : box21995_14_gram252_left.bind (run row21995Orientation.signs 88 0xa187a87571a4a174a164a854a5b385b3b3828472a372853275328132a5b184b174b154b1a2b142b1b781b47182717321a6b074ba71ba73b8a187a087a164a8b261b2a2b1a0b184917491b7819781b721a6b0a1b091b0b690b460946071baa087a164a06498b382b380b3a8b261b260b27052b73275328132a6b0b69071208410b3103210a187a087738585b382b380b3908382538053a8b2a0b260b2705275327132b351b251b0517321325021505310) = box21995_14_gram253_run64 :=
  run_from_eq row21995Orientation.signs 32 56 0xa187a87571a4a174a164a854a5b385b3b3828472a372853275328132a5b184b174b154b1a2b142b1b781b47182717321a6b074ba71ba73b8a187a087a164a8b261b2a2b1a0b184917491b7819781b721a6b0a1b091b0b690b460946071baa087a164a06498b382b380b3a8b261b260b27052b73275328132a6b0b69071208410b3103210a187a087738585b382b380b3908382538053a8b2a0b260b2705275327132b351b251b0517321325021505310 box21995_14_gram253_run0_eq (run_from_eq row21995Orientation.signs 32 24 0xa187a87571a4a174a164a854a5b385b3b3828472a372853275328132a5b184b174b154b1a2b142b1b781b47182717321a6b074ba71ba73b8a187a087a164a8b261b2a2b1a0b184917491b7819781b721a6b0a1b091b0b690b460946071baa087a164a06498b382b380b3a8b261b260b2 box21995_14_gram253_run32_eq (box21995_14_gram253_run64_eq))

def box21995_14_gram253 : Tree 12 := .close 88 0xa187a87571a4a174a164a854a5b385b3b3828472a372853275328132a5b184b174b154b1a2b142b1b781b47182717321a6b074ba71ba73b8a187a087a164a8b261b2a2b1a0b184917491b7819781b721a6b0a1b091b0b690b460946071baa087a164a06498b382b380b3a8b261b260b27052b73275328132a6b0b69071208410b3103210a187a087738585b382b380b3908382538053a8b2a0b260b2705275327132b351b251b0517321325021505310
private theorem box21995_14_gram253_checked : box21995_14_gram253.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram252_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram253_run (by decide +kernel)

private def box21995_14_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram252_right.bind (run row21995Orientation.signs 32 0xb173b753b38275327132b781537182713271732171ba73b8a187a16461b2753281328271b721a6b0b69071baa0877385a164a06485b382b380b39083a8b261b260b27052b7327532a6b0b690b7207120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram254_run0 : Option (Grid 12) := box21995_14_gram254_run0Rows.map Grid.ofRows
private theorem box21995_14_gram254_run0_eq : (box21995_14_gram252_right.bind (run row21995Orientation.signs 32 0xb173b753b38275327132b781537182713271732171ba73b8a187a16461b2753281328271b721a6b0b69071baa0877385a164a06485b382b380b39083a8b261b260b27052b7327532a6b0b690b7207120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310)) = box21995_14_gram254_run0 := by decide +kernel

private def box21995_14_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram254_run0.bind (run row21995Orientation.signs 30 0xb173b753b38275327132b781537182713271732171ba73b8a187a16461b2753281328271b721a6b0b69071baa0877385a164a06485b382b380b39083))).map Grid.toRows)
private def box21995_14_gram254_run32 : Option (Grid 12) := box21995_14_gram254_run32Rows.map Grid.ofRows
private theorem box21995_14_gram254_run32_eq : (box21995_14_gram254_run0.bind (run row21995Orientation.signs 30 0xb173b753b38275327132b781537182713271732171ba73b8a187a16461b2753281328271b721a6b0b69071baa0877385a164a06485b382b380b39083)) = box21995_14_gram254_run32 := by decide +kernel

private theorem box21995_14_gram254_run : box21995_14_gram252_right.bind (run row21995Orientation.signs 62 0xb173b753b38275327132b781537182713271732171ba73b8a187a16461b2753281328271b721a6b0b69071baa0877385a164a06485b382b380b39083a8b261b260b27052b7327532a6b0b690b7207120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310) = box21995_14_gram254_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0xb173b753b38275327132b781537182713271732171ba73b8a187a16461b2753281328271b721a6b0b69071baa0877385a164a06485b382b380b39083a8b261b260b27052b7327532a6b0b690b7207120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310 box21995_14_gram254_run0_eq (box21995_14_gram254_run32_eq)

def box21995_14_gram254 : Tree 12 := .close 62 0xb173b753b38275327132b781537182713271732171ba73b8a187a16461b2753281328271b721a6b0b69071baa0877385a164a06485b382b380b39083a8b261b260b27052b7327532a6b0b690b7207120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310
private theorem box21995_14_gram254_checked : box21995_14_gram254.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram252_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram254_run (by decide +kernel)

def box21995_14_gram252 : Tree 12 := .split 17 0xb69060b2b6907385908360b27532b690738598b382b380b360b2b690b310b251b051 0 5 (179789514513526) box21995_14_gram253 box21995_14_gram254
private theorem box21995_14_gram252_checked : box21995_14_gram252.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram248_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram252_run box21995_14_gram252_left_eq box21995_14_gram252_right_eq box21995_14_gram253_checked box21995_14_gram254_checked

def box21995_14_gram248 : Tree 12 := .split 8 0x70327120321080537032325021505310 1 11 (107170656661913) box21995_14_gram249 box21995_14_gram252
private theorem box21995_14_gram248_checked : box21995_14_gram248.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram247_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram248_run box21995_14_gram248_left_eq box21995_14_gram248_right_eq box21995_14_gram249_checked box21995_14_gram252_checked

private def box21995_14_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram247_right.bind (run row21995Orientation.signs 9 0x703271203210908380537032325021505310))).map Grid.toRows)
private def box21995_14_gram255_run0 : Option (Grid 12) := box21995_14_gram255_run0Rows.map Grid.ofRows
private theorem box21995_14_gram255_run0_eq : (box21995_14_gram247_right.bind (run row21995Orientation.signs 9 0x703271203210908380537032325021505310)) = box21995_14_gram255_run0 := by decide +kernel

private theorem box21995_14_gram255_run : box21995_14_gram247_right.bind (run row21995Orientation.signs 9 0x703271203210908380537032325021505310) = box21995_14_gram255_run0 :=
  box21995_14_gram255_run0_eq

private def box21995_14_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram255_run0 0 0 1 11 (107170656661913) false).map Grid.toRows)
private def box21995_14_gram255_left : Option (Grid 12) := box21995_14_gram255_leftRows.map Grid.ofRows
private theorem box21995_14_gram255_left_eq : splitChild? row21995Orientation.signs box21995_14_gram255_run0 0 0 1 11 (107170656661913) false = box21995_14_gram255_left := by decide +kernel

private def box21995_14_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram255_run0 0 0 1 11 (107170656661913) true).map Grid.toRows)
private def box21995_14_gram255_right : Option (Grid 12) := box21995_14_gram255_rightRows.map Grid.ofRows
private theorem box21995_14_gram255_right_eq : splitChild? row21995Orientation.signs box21995_14_gram255_run0 0 0 1 11 (107170656661913) true = box21995_14_gram255_right := by decide +kernel

private def box21995_14_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram255_left.bind (run row21995Orientation.signs 12 0xb69060b2b69060b2b690738582b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram256_run0 : Option (Grid 12) := box21995_14_gram256_run0Rows.map Grid.ofRows
private theorem box21995_14_gram256_run0_eq : (box21995_14_gram255_left.bind (run row21995Orientation.signs 12 0xb69060b2b69060b2b690738582b360b2b690b310b251b051)) = box21995_14_gram256_run0 := by decide +kernel

private theorem box21995_14_gram256_run : box21995_14_gram255_left.bind (run row21995Orientation.signs 12 0xb69060b2b69060b2b690738582b360b2b690b310b251b051) = box21995_14_gram256_run0 :=
  box21995_14_gram256_run0_eq

private def box21995_14_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram256_run0 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram256_left : Option (Grid 12) := box21995_14_gram256_leftRows.map Grid.ofRows
private theorem box21995_14_gram256_left_eq : splitChild? row21995Orientation.signs box21995_14_gram256_run0 0 0 0 5 (185160406736977) false = box21995_14_gram256_left := by decide +kernel

private def box21995_14_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram256_run0 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram256_right : Option (Grid 12) := box21995_14_gram256_rightRows.map Grid.ofRows
private theorem box21995_14_gram256_right_eq : splitChild? row21995Orientation.signs box21995_14_gram256_run0 0 0 0 5 (185160406736977) true = box21995_14_gram256_right := by decide +kernel

private def box21995_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram256_left.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b39083a8b261b260b27052b732753240b1a6b0b690b460b7207120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram257_run0 : Option (Grid 12) := box21995_14_gram257_run0Rows.map Grid.ofRows
private theorem box21995_14_gram257_run0_eq : (box21995_14_gram256_left.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b39083a8b261b260b27052b732753240b1a6b0b690b460b7207120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310)) = box21995_14_gram257_run0 := by decide +kernel

private def box21995_14_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram257_run0.bind (run row21995Orientation.signs 15 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b39083a8b261b2))).map Grid.toRows)
private def box21995_14_gram257_run32 : Option (Grid 12) := box21995_14_gram257_run32Rows.map Grid.ofRows
private theorem box21995_14_gram257_run32_eq : (box21995_14_gram257_run0.bind (run row21995Orientation.signs 15 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b39083a8b261b2)) = box21995_14_gram257_run32 := by decide +kernel

private theorem box21995_14_gram257_run : box21995_14_gram256_left.bind (run row21995Orientation.signs 47 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b39083a8b261b260b27052b732753240b1a6b0b690b460b7207120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310) = box21995_14_gram257_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b39083a8b261b260b27052b732753240b1a6b0b690b460b7207120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310 box21995_14_gram257_run0_eq (box21995_14_gram257_run32_eq)

def box21995_14_gram257 : Tree 12 := .close 47 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b39083a8b261b260b27052b732753240b1a6b0b690b460b7207120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310
private theorem box21995_14_gram257_checked : box21995_14_gram257.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram256_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram257_run (by decide +kernel)

private def box21995_14_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram256_right.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b2b7627052b732753240b17621a6b061b0b690b4607120b310a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram258_run0 : Option (Grid 12) := box21995_14_gram258_run0Rows.map Grid.ofRows
private theorem box21995_14_gram258_run0_eq : (box21995_14_gram256_right.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b2b7627052b732753240b17621a6b061b0b690b4607120b310a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram258_run0 := by decide +kernel

private def box21995_14_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram258_run0.bind (run row21995Orientation.signs 13 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b2))).map Grid.toRows)
private def box21995_14_gram258_run32 : Option (Grid 12) := box21995_14_gram258_run32Rows.map Grid.ofRows
private theorem box21995_14_gram258_run32_eq : (box21995_14_gram258_run0.bind (run row21995Orientation.signs 13 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b2)) = box21995_14_gram258_run32 := by decide +kernel

private theorem box21995_14_gram258_run : box21995_14_gram256_right.bind (run row21995Orientation.signs 45 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b2b7627052b732753240b17621a6b061b0b690b4607120b310a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram258_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b2b7627052b732753240b17621a6b061b0b690b4607120b310a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram258_run0_eq (box21995_14_gram258_run32_eq)

def box21995_14_gram258 : Tree 12 := .close 45 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b2b7627052b732753240b17621a6b061b0b690b4607120b310a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram258_checked : box21995_14_gram258.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram256_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram258_run (by decide +kernel)

def box21995_14_gram256 : Tree 12 := .split 12 0xb69060b2b69060b2b690738582b360b2b690b310b251b051 0 5 (185160406736977) box21995_14_gram257 box21995_14_gram258
private theorem box21995_14_gram256_checked : box21995_14_gram256.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram255_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram256_run box21995_14_gram256_left_eq box21995_14_gram256_right_eq box21995_14_gram257_checked box21995_14_gram258_checked

private def box21995_14_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram255_right.bind (run row21995Orientation.signs 8 0xb690738582b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram259_run0 : Option (Grid 12) := box21995_14_gram259_run0Rows.map Grid.ofRows
private theorem box21995_14_gram259_run0_eq : (box21995_14_gram255_right.bind (run row21995Orientation.signs 8 0xb690738582b360b2b690b310b251b051)) = box21995_14_gram259_run0 := by decide +kernel

private theorem box21995_14_gram259_run : box21995_14_gram255_right.bind (run row21995Orientation.signs 8 0xb690738582b360b2b690b310b251b051) = box21995_14_gram259_run0 :=
  box21995_14_gram259_run0_eq

private def box21995_14_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram259_run0 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram259_left : Option (Grid 12) := box21995_14_gram259_leftRows.map Grid.ofRows
private theorem box21995_14_gram259_left_eq : splitChild? row21995Orientation.signs box21995_14_gram259_run0 0 0 0 5 (185160406736977) false = box21995_14_gram259_left := by decide +kernel

private def box21995_14_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram259_run0 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram259_right : Option (Grid 12) := box21995_14_gram259_rightRows.map Grid.ofRows
private theorem box21995_14_gram259_right_eq : splitChild? row21995Orientation.signs box21995_14_gram259_run0 0 0 0 5 (185160406736977) true = box21995_14_gram259_right := by decide +kernel

private def box21995_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram259_left.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a064a8b261b260b27052b732753240b1a6b0b690b460b72071203210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram260_run0 : Option (Grid 12) := box21995_14_gram260_run0Rows.map Grid.ofRows
private theorem box21995_14_gram260_run0_eq : (box21995_14_gram259_left.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a064a8b261b260b27052b732753240b1a6b0b690b460b72071203210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310)) = box21995_14_gram260_run0 := by decide +kernel

private def box21995_14_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram260_run0.bind (run row21995Orientation.signs 11 0xb1a7a187a16461b2b721a6b0b69071baa087a164a064))).map Grid.toRows)
private def box21995_14_gram260_run32 : Option (Grid 12) := box21995_14_gram260_run32Rows.map Grid.ofRows
private theorem box21995_14_gram260_run32_eq : (box21995_14_gram260_run0.bind (run row21995Orientation.signs 11 0xb1a7a187a16461b2b721a6b0b69071baa087a164a064)) = box21995_14_gram260_run32 := by decide +kernel

private theorem box21995_14_gram260_run : box21995_14_gram259_left.bind (run row21995Orientation.signs 43 0xb1a7a187a16461b2b721a6b0b69071baa087a164a064a8b261b260b27052b732753240b1a6b0b690b460b72071203210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310) = box21995_14_gram260_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xb1a7a187a16461b2b721a6b0b69071baa087a164a064a8b261b260b27052b732753240b1a6b0b690b460b72071203210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310 box21995_14_gram260_run0_eq (box21995_14_gram260_run32_eq)

def box21995_14_gram260 : Tree 12 := .close 43 0xb1a7a187a16461b2b721a6b0b69071baa087a164a064a8b261b260b27052b732753240b1a6b0b690b460b72071203210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310
private theorem box21995_14_gram260_checked : box21995_14_gram260.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram259_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram260_run (by decide +kernel)

private def box21995_14_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram259_right.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b240b1a6b0b690b460b7207120b310a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram261_run0 : Option (Grid 12) := box21995_14_gram261_run0Rows.map Grid.ofRows
private theorem box21995_14_gram261_run0_eq : (box21995_14_gram259_right.bind (run row21995Orientation.signs 32 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b240b1a6b0b690b460b7207120b310a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram261_run0 := by decide +kernel

private def box21995_14_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram261_run0.bind (run row21995Orientation.signs 6 0xb1a7a187a16461b2b721a6b0))).map Grid.toRows)
private def box21995_14_gram261_run32 : Option (Grid 12) := box21995_14_gram261_run32Rows.map Grid.ofRows
private theorem box21995_14_gram261_run32_eq : (box21995_14_gram261_run0.bind (run row21995Orientation.signs 6 0xb1a7a187a16461b2b721a6b0)) = box21995_14_gram261_run32 := by decide +kernel

private theorem box21995_14_gram261_run : box21995_14_gram259_right.bind (run row21995Orientation.signs 38 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b240b1a6b0b690b460b7207120b310a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram261_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b240b1a6b0b690b460b7207120b310a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram261_run0_eq (box21995_14_gram261_run32_eq)

def box21995_14_gram261 : Tree 12 := .close 38 0xb1a7a187a16461b2b721a6b0b69071baa087a164a06480b3a8b261b260b240b1a6b0b690b460b7207120b310a08782b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram261_checked : box21995_14_gram261.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram259_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram261_run (by decide +kernel)

def box21995_14_gram259 : Tree 12 := .split 8 0xb690738582b360b2b690b310b251b051 0 5 (185160406736977) box21995_14_gram260 box21995_14_gram261
private theorem box21995_14_gram259_checked : box21995_14_gram259.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram255_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram259_run box21995_14_gram259_left_eq box21995_14_gram259_right_eq box21995_14_gram260_checked box21995_14_gram261_checked

def box21995_14_gram255 : Tree 12 := .split 9 0x703271203210908380537032325021505310 1 11 (107170656661913) box21995_14_gram256 box21995_14_gram259
private theorem box21995_14_gram255_checked : box21995_14_gram255.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram247_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram255_run box21995_14_gram255_left_eq box21995_14_gram255_right_eq box21995_14_gram256_checked box21995_14_gram259_checked

def box21995_14_gram247 : Tree 12 := .split 3 0x98b3b310b051 0 5 (182474960625252) box21995_14_gram248 box21995_14_gram255
theorem box21995_14_gram247_checked : box21995_14_gram247.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram246_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram247_run box21995_14_gram247_left_eq box21995_14_gram247_right_eq box21995_14_gram248_checked box21995_14_gram255_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
