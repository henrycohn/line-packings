module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram45_left.bind (run row21995Orientation.signs 3 0xb720b251b051))).map Grid.toRows)
private def box21995_12_gram46_run0 : Option (Grid 12) := box21995_12_gram46_run0Rows.map Grid.ofRows
private theorem box21995_12_gram46_run0_eq : (box21995_12_gram45_left.bind (run row21995Orientation.signs 3 0xb720b251b051)) = box21995_12_gram46_run0 := by decide +kernel

private theorem box21995_12_gram46_run : box21995_12_gram45_left.bind (run row21995Orientation.signs 3 0xb720b251b051) = box21995_12_gram46_run0 :=
  box21995_12_gram46_run0_eq

private def box21995_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram46_run0 0 0 0 5 (176368198323610) false).map Grid.toRows)
private def box21995_12_gram46_left : Option (Grid 12) := box21995_12_gram46_leftRows.map Grid.ofRows
private theorem box21995_12_gram46_left_eq : splitChild? row21995Orientation.signs box21995_12_gram46_run0 0 0 0 5 (176368198323610) false = box21995_12_gram46_left := by decide +kernel

private def box21995_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram46_run0 0 0 0 5 (176368198323610) true).map Grid.toRows)
private def box21995_12_gram46_right : Option (Grid 12) := box21995_12_gram46_rightRows.map Grid.ofRows
private theorem box21995_12_gram46_right_eq : splitChild? row21995Orientation.signs box21995_12_gram46_run0 0 0 0 5 (176368198323610) true = box21995_12_gram46_right := by decide +kernel

private def box21995_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram46_left.bind (run row21995Orientation.signs 20 0x21307120321071322130321021303210a187a8b27132b25121307120321073857032325021505310))).map Grid.toRows)
private def box21995_12_gram47_run0 : Option (Grid 12) := box21995_12_gram47_run0Rows.map Grid.ofRows
private theorem box21995_12_gram47_run0_eq : (box21995_12_gram46_left.bind (run row21995Orientation.signs 20 0x21307120321071322130321021303210a187a8b27132b25121307120321073857032325021505310)) = box21995_12_gram47_run0 := by decide +kernel

private theorem box21995_12_gram47_run : box21995_12_gram46_left.bind (run row21995Orientation.signs 20 0x21307120321071322130321021303210a187a8b27132b25121307120321073857032325021505310) = box21995_12_gram47_run0 :=
  box21995_12_gram47_run0_eq

private def box21995_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram47_run0 0 0 1 11 (76395330172830) false).map Grid.toRows)
private def box21995_12_gram47_left : Option (Grid 12) := box21995_12_gram47_leftRows.map Grid.ofRows
private theorem box21995_12_gram47_left_eq : splitChild? row21995Orientation.signs box21995_12_gram47_run0 0 0 1 11 (76395330172830) false = box21995_12_gram47_left := by decide +kernel

private def box21995_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram47_run0 0 0 1 11 (76395330172830) true).map Grid.toRows)
private def box21995_12_gram47_right : Option (Grid 12) := box21995_12_gram47_rightRows.map Grid.ofRows
private theorem box21995_12_gram47_right_eq : splitChild? row21995Orientation.signs box21995_12_gram47_run0 0 0 1 11 (76395330172830) true = box21995_12_gram47_right := by decide +kernel

private def box21995_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram47_left.bind (run row21995Orientation.signs 21 0xa0b1a164a6b0a0b1a164a6b0a0b1a164a6b061b2a0b2a0b1b690b310b210a1b8a8b785b1b781b251b051))).map Grid.toRows)
private def box21995_12_gram48_run0 : Option (Grid 12) := box21995_12_gram48_run0Rows.map Grid.ofRows
private theorem box21995_12_gram48_run0_eq : (box21995_12_gram47_left.bind (run row21995Orientation.signs 21 0xa0b1a164a6b0a0b1a164a6b0a0b1a164a6b061b2a0b2a0b1b690b310b210a1b8a8b785b1b781b251b051)) = box21995_12_gram48_run0 := by decide +kernel

private theorem box21995_12_gram48_run : box21995_12_gram47_left.bind (run row21995Orientation.signs 21 0xa0b1a164a6b0a0b1a164a6b0a0b1a164a6b061b2a0b2a0b1b690b310b210a1b8a8b785b1b781b251b051) = box21995_12_gram48_run0 :=
  box21995_12_gram48_run0_eq

private def box21995_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram48_run0 0 0 0 5 (170997806389438) false).map Grid.toRows)
private def box21995_12_gram48_left : Option (Grid 12) := box21995_12_gram48_leftRows.map Grid.ofRows
private theorem box21995_12_gram48_left_eq : splitChild? row21995Orientation.signs box21995_12_gram48_run0 0 0 0 5 (170997806389438) false = box21995_12_gram48_left := by decide +kernel

private def box21995_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram48_run0 0 0 0 5 (170997806389438) true).map Grid.toRows)
private def box21995_12_gram48_right : Option (Grid 12) := box21995_12_gram48_rightRows.map Grid.ofRows
private theorem box21995_12_gram48_right_eq : splitChild? row21995Orientation.signs box21995_12_gram48_run0 0 0 0 5 (170997806389438) true = box21995_12_gram48_right := by decide +kernel

private def box21995_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram48_left.bind (run row21995Orientation.signs 30 0xb62121502130b210321061a4b2515021a6b0b690a1b89083805361b28132a0b121303210a1b8a16498b3825361b2813282b1b351b251b05121505310))).map Grid.toRows)
private def box21995_12_gram49_run0 : Option (Grid 12) := box21995_12_gram49_run0Rows.map Grid.ofRows
private theorem box21995_12_gram49_run0_eq : (box21995_12_gram48_left.bind (run row21995Orientation.signs 30 0xb62121502130b210321061a4b2515021a6b0b690a1b89083805361b28132a0b121303210a1b8a16498b3825361b2813282b1b351b251b05121505310)) = box21995_12_gram49_run0 := by decide +kernel

private theorem box21995_12_gram49_run : box21995_12_gram48_left.bind (run row21995Orientation.signs 30 0xb62121502130b210321061a4b2515021a6b0b690a1b89083805361b28132a0b121303210a1b8a16498b3825361b2813282b1b351b251b05121505310) = box21995_12_gram49_run0 :=
  box21995_12_gram49_run0_eq

def box21995_12_gram49 : Tree 12 := .close 30 0xb62121502130b210321061a4b2515021a6b0b690a1b89083805361b28132a0b121303210a1b8a16498b3825361b2813282b1b351b251b05121505310
private theorem box21995_12_gram49_checked : box21995_12_gram49.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram49_run (by decide +kernel)

private def box21995_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram48_right.bind (run row21995Orientation.signs 32 0x8621864084ba81baa1b882a7a28761a4a264a164825361b2a8b1a6b186b185b184b142b140b1b4a1b690b4602130321081baa1b8867561a4a164908365b261b2813282b140b1b4a1b251a6b076b0b690b490946021303210a1b884a798b39083825380538132a8b174b182b1a0b1b251b46021307120b3103210a1b8a16498b38253815361b2b351b251b051a6b021505310))).map Grid.toRows)
private def box21995_12_gram50_run0 : Option (Grid 12) := box21995_12_gram50_run0Rows.map Grid.ofRows
private theorem box21995_12_gram50_run0_eq : (box21995_12_gram48_right.bind (run row21995Orientation.signs 32 0x8621864084ba81baa1b882a7a28761a4a264a164825361b2a8b1a6b186b185b184b142b140b1b4a1b690b4602130321081baa1b8867561a4a164908365b261b2813282b140b1b4a1b251a6b076b0b690b490946021303210a1b884a798b39083825380538132a8b174b182b1a0b1b251b46021307120b3103210a1b8a16498b38253815361b2b351b251b051a6b021505310)) = box21995_12_gram50_run0 := by decide +kernel

private def box21995_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram50_run0.bind (run row21995Orientation.signs 32 0x8621864084ba81baa1b882a7a28761a4a264a164825361b2a8b1a6b186b185b184b142b140b1b4a1b690b4602130321081baa1b8867561a4a164908365b261b2813282b140b1b4a1b251a6b076b0b690b490))).map Grid.toRows)
private def box21995_12_gram50_run32 : Option (Grid 12) := box21995_12_gram50_run32Rows.map Grid.ofRows
private theorem box21995_12_gram50_run32_eq : (box21995_12_gram50_run0.bind (run row21995Orientation.signs 32 0x8621864084ba81baa1b882a7a28761a4a264a164825361b2a8b1a6b186b185b184b142b140b1b4a1b690b4602130321081baa1b8867561a4a164908365b261b2813282b140b1b4a1b251a6b076b0b690b490)) = box21995_12_gram50_run32 := by decide +kernel

private def box21995_12_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram50_run32.bind (run row21995Orientation.signs 9 0x8621864084ba81baa1b882a7a28761a4a264))).map Grid.toRows)
private def box21995_12_gram50_run64 : Option (Grid 12) := box21995_12_gram50_run64Rows.map Grid.ofRows
private theorem box21995_12_gram50_run64_eq : (box21995_12_gram50_run32.bind (run row21995Orientation.signs 9 0x8621864084ba81baa1b882a7a28761a4a264)) = box21995_12_gram50_run64 := by decide +kernel

private theorem box21995_12_gram50_run : box21995_12_gram48_right.bind (run row21995Orientation.signs 73 0x8621864084ba81baa1b882a7a28761a4a264a164825361b2a8b1a6b186b185b184b142b140b1b4a1b690b4602130321081baa1b8867561a4a164908365b261b2813282b140b1b4a1b251a6b076b0b690b490946021303210a1b884a798b39083825380538132a8b174b182b1a0b1b251b46021307120b3103210a1b8a16498b38253815361b2b351b251b051a6b021505310) = box21995_12_gram50_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0x8621864084ba81baa1b882a7a28761a4a264a164825361b2a8b1a6b186b185b184b142b140b1b4a1b690b4602130321081baa1b8867561a4a164908365b261b2813282b140b1b4a1b251a6b076b0b690b490946021303210a1b884a798b39083825380538132a8b174b182b1a0b1b251b46021307120b3103210a1b8a16498b38253815361b2b351b251b051a6b021505310 box21995_12_gram50_run0_eq (run_from_eq row21995Orientation.signs 32 9 0x8621864084ba81baa1b882a7a28761a4a264a164825361b2a8b1a6b186b185b184b142b140b1b4a1b690b4602130321081baa1b8867561a4a164908365b261b2813282b140b1b4a1b251a6b076b0b690b490 box21995_12_gram50_run32_eq (box21995_12_gram50_run64_eq))

def box21995_12_gram50 : Tree 12 := .close 73 0x8621864084ba81baa1b882a7a28761a4a264a164825361b2a8b1a6b186b185b184b142b140b1b4a1b690b4602130321081baa1b8867561a4a164908365b261b2813282b140b1b4a1b251a6b076b0b690b490946021303210a1b884a798b39083825380538132a8b174b182b1a0b1b251b46021307120b3103210a1b8a16498b38253815361b2b351b251b051a6b021505310
private theorem box21995_12_gram50_checked : box21995_12_gram50.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram50_run (by decide +kernel)

def box21995_12_gram48 : Tree 12 := .split 21 0xa0b1a164a6b0a0b1a164a6b0a0b1a164a6b061b2a0b2a0b1b690b310b210a1b8a8b785b1b781b251b051 0 5 (170997806389438) box21995_12_gram49 box21995_12_gram50
private theorem box21995_12_gram48_checked : box21995_12_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram48_run box21995_12_gram48_left_eq box21995_12_gram48_right_eq box21995_12_gram49_checked box21995_12_gram50_checked

private def box21995_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram47_right.bind (run row21995Orientation.signs 28 0xa0b1a164a6b0a0b1a164a6b0a0b1a164a6b0a0b1a164a6b0a1b8a8b1a0b1a164a6b061b2a0b2a0b1b690b210a1b8a8b785b1b781b251b051))).map Grid.toRows)
private def box21995_12_gram51_run0 : Option (Grid 12) := box21995_12_gram51_run0Rows.map Grid.ofRows
private theorem box21995_12_gram51_run0_eq : (box21995_12_gram47_right.bind (run row21995Orientation.signs 28 0xa0b1a164a6b0a0b1a164a6b0a0b1a164a6b0a0b1a164a6b0a1b8a8b1a0b1a164a6b061b2a0b2a0b1b690b210a1b8a8b785b1b781b251b051)) = box21995_12_gram51_run0 := by decide +kernel

private theorem box21995_12_gram51_run : box21995_12_gram47_right.bind (run row21995Orientation.signs 28 0xa0b1a164a6b0a0b1a164a6b0a0b1a164a6b0a0b1a164a6b0a1b8a8b1a0b1a164a6b061b2a0b2a0b1b690b210a1b8a8b785b1b781b251b051) = box21995_12_gram51_run0 :=
  box21995_12_gram51_run0_eq

private def box21995_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram51_run0 0 0 0 5 (170997806389438) false).map Grid.toRows)
private def box21995_12_gram51_left : Option (Grid 12) := box21995_12_gram51_leftRows.map Grid.ofRows
private theorem box21995_12_gram51_left_eq : splitChild? row21995Orientation.signs box21995_12_gram51_run0 0 0 0 5 (170997806389438) false = box21995_12_gram51_left := by decide +kernel

private def box21995_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram51_run0 0 0 0 5 (170997806389438) true).map Grid.toRows)
private def box21995_12_gram51_right : Option (Grid 12) := box21995_12_gram51_rightRows.map Grid.ofRows
private theorem box21995_12_gram51_right_eq : splitChild? row21995Orientation.signs box21995_12_gram51_run0 0 0 0 5 (170997806389438) true = box21995_12_gram51_right := by decide +kernel

private def box21995_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram51_left.bind (run row21995Orientation.signs 32 0xb2818271b261b690215021307120321081ba71ba61a4a164908361b2b732b3215021a6b0b6902130b2103210a1b8a087738598b390838053705275328132a8b185b182b1a0b1b251b321732121305320712032107385a16498b38253705361b27532813282b1b351b251b051b321a6b021505310))).map Grid.toRows)
private def box21995_12_gram52_run0 : Option (Grid 12) := box21995_12_gram52_run0Rows.map Grid.ofRows
private theorem box21995_12_gram52_run0_eq : (box21995_12_gram51_left.bind (run row21995Orientation.signs 32 0xb2818271b261b690215021307120321081ba71ba61a4a164908361b2b732b3215021a6b0b6902130b2103210a1b8a087738598b390838053705275328132a8b185b182b1a0b1b251b321732121305320712032107385a16498b38253705361b27532813282b1b351b251b051b321a6b021505310)) = box21995_12_gram52_run0 := by decide +kernel

private def box21995_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram52_run0.bind (run row21995Orientation.signs 26 0xb2818271b261b690215021307120321081ba71ba61a4a164908361b2b732b3215021a6b0b6902130b2103210a1b8a087738598b3))).map Grid.toRows)
private def box21995_12_gram52_run32 : Option (Grid 12) := box21995_12_gram52_run32Rows.map Grid.ofRows
private theorem box21995_12_gram52_run32_eq : (box21995_12_gram52_run0.bind (run row21995Orientation.signs 26 0xb2818271b261b690215021307120321081ba71ba61a4a164908361b2b732b3215021a6b0b6902130b2103210a1b8a087738598b3)) = box21995_12_gram52_run32 := by decide +kernel

private theorem box21995_12_gram52_run : box21995_12_gram51_left.bind (run row21995Orientation.signs 58 0xb2818271b261b690215021307120321081ba71ba61a4a164908361b2b732b3215021a6b0b6902130b2103210a1b8a087738598b390838053705275328132a8b185b182b1a0b1b251b321732121305320712032107385a16498b38253705361b27532813282b1b351b251b051b321a6b021505310) = box21995_12_gram52_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0xb2818271b261b690215021307120321081ba71ba61a4a164908361b2b732b3215021a6b0b6902130b2103210a1b8a087738598b390838053705275328132a8b185b182b1a0b1b251b321732121305320712032107385a16498b38253705361b27532813282b1b351b251b051b321a6b021505310 box21995_12_gram52_run0_eq (box21995_12_gram52_run32_eq)

def box21995_12_gram52 : Tree 12 := .close 58 0xb2818271b261b690215021307120321081ba71ba61a4a164908361b2b732b3215021a6b0b6902130b2103210a1b8a087738598b390838053705275328132a8b185b182b1a0b1b251b321732121305320712032107385a16498b38253705361b27532813282b1b351b251b051b321a6b021505310
private theorem box21995_12_gram52_checked : box21995_12_gram52.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram52_run (by decide +kernel)

private def box21995_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram51_right.bind (run row21995Orientation.signs 32 0xa872a8b1a2b182b1a2718271b261b621b6402130321081ba71baa1b8a28761a4a16461b2b762a8b1a6b176b140b1b4a1b781b461b69021307120321081baa1b861a4a164908361b2813282b1b251a6b0b69021303210a1b898b3908381327132a8b182b1a0b12130b3103210a1b87385a16498b3825381538053705361b2b351b251b051b321a6b021505310))).map Grid.toRows)
private def box21995_12_gram53_run0 : Option (Grid 12) := box21995_12_gram53_run0Rows.map Grid.ofRows
private theorem box21995_12_gram53_run0_eq : (box21995_12_gram51_right.bind (run row21995Orientation.signs 32 0xa872a8b1a2b182b1a2718271b261b621b6402130321081ba71baa1b8a28761a4a16461b2b762a8b1a6b176b140b1b4a1b781b461b69021307120321081baa1b861a4a164908361b2813282b1b251a6b0b69021303210a1b898b3908381327132a8b182b1a0b12130b3103210a1b87385a16498b3825381538053705361b2b351b251b051b321a6b021505310)) = box21995_12_gram53_run0 := by decide +kernel

private def box21995_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram53_run0.bind (run row21995Orientation.signs 32 0xa872a8b1a2b182b1a2718271b261b621b6402130321081ba71baa1b8a28761a4a16461b2b762a8b1a6b176b140b1b4a1b781b461b69021307120321081baa1b861a4a164908361b2813282b1))).map Grid.toRows)
private def box21995_12_gram53_run32 : Option (Grid 12) := box21995_12_gram53_run32Rows.map Grid.ofRows
private theorem box21995_12_gram53_run32_eq : (box21995_12_gram53_run0.bind (run row21995Orientation.signs 32 0xa872a8b1a2b182b1a2718271b261b621b6402130321081ba71baa1b8a28761a4a16461b2b762a8b1a6b176b140b1b4a1b781b461b69021307120321081baa1b861a4a164908361b2813282b1)) = box21995_12_gram53_run32 := by decide +kernel

private def box21995_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram53_run32.bind (run row21995Orientation.signs 6 0xa872a8b1a2b182b1a2718271))).map Grid.toRows)
private def box21995_12_gram53_run64 : Option (Grid 12) := box21995_12_gram53_run64Rows.map Grid.ofRows
private theorem box21995_12_gram53_run64_eq : (box21995_12_gram53_run32.bind (run row21995Orientation.signs 6 0xa872a8b1a2b182b1a2718271)) = box21995_12_gram53_run64 := by decide +kernel

private theorem box21995_12_gram53_run : box21995_12_gram51_right.bind (run row21995Orientation.signs 70 0xa872a8b1a2b182b1a2718271b261b621b6402130321081ba71baa1b8a28761a4a16461b2b762a8b1a6b176b140b1b4a1b781b461b69021307120321081baa1b861a4a164908361b2813282b1b251a6b0b69021303210a1b898b3908381327132a8b182b1a0b12130b3103210a1b87385a16498b3825381538053705361b2b351b251b051b321a6b021505310) = box21995_12_gram53_run64 :=
  run_from_eq row21995Orientation.signs 32 38 0xa872a8b1a2b182b1a2718271b261b621b6402130321081ba71baa1b8a28761a4a16461b2b762a8b1a6b176b140b1b4a1b781b461b69021307120321081baa1b861a4a164908361b2813282b1b251a6b0b69021303210a1b898b3908381327132a8b182b1a0b12130b3103210a1b87385a16498b3825381538053705361b2b351b251b051b321a6b021505310 box21995_12_gram53_run0_eq (run_from_eq row21995Orientation.signs 32 6 0xa872a8b1a2b182b1a2718271b261b621b6402130321081ba71baa1b8a28761a4a16461b2b762a8b1a6b176b140b1b4a1b781b461b69021307120321081baa1b861a4a164908361b2813282b1 box21995_12_gram53_run32_eq (box21995_12_gram53_run64_eq))

def box21995_12_gram53 : Tree 12 := .close 70 0xa872a8b1a2b182b1a2718271b261b621b6402130321081ba71baa1b8a28761a4a16461b2b762a8b1a6b176b140b1b4a1b781b461b69021307120321081baa1b861a4a164908361b2813282b1b251a6b0b69021303210a1b898b3908381327132a8b182b1a0b12130b3103210a1b87385a16498b3825381538053705361b2b351b251b051b321a6b021505310
private theorem box21995_12_gram53_checked : box21995_12_gram53.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram53_run (by decide +kernel)

def box21995_12_gram51 : Tree 12 := .split 28 0xa0b1a164a6b0a0b1a164a6b0a0b1a164a6b0a0b1a164a6b0a1b8a8b1a0b1a164a6b061b2a0b2a0b1b690b210a1b8a8b785b1b781b251b051 0 5 (170997806389438) box21995_12_gram52 box21995_12_gram53
private theorem box21995_12_gram51_checked : box21995_12_gram51.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram51_run box21995_12_gram51_left_eq box21995_12_gram51_right_eq box21995_12_gram52_checked box21995_12_gram53_checked

def box21995_12_gram47 : Tree 12 := .split 20 0x21307120321071322130321021303210a187a8b27132b25121307120321073857032325021505310 1 11 (76395330172830) box21995_12_gram48 box21995_12_gram51
private theorem box21995_12_gram47_checked : box21995_12_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram47_run box21995_12_gram47_left_eq box21995_12_gram47_right_eq box21995_12_gram48_checked box21995_12_gram51_checked

private def box21995_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram46_right.bind (run row21995Orientation.signs 8 0x71327120321070327385325021505310))).map Grid.toRows)
private def box21995_12_gram54_run0 : Option (Grid 12) := box21995_12_gram54_run0Rows.map Grid.ofRows
private theorem box21995_12_gram54_run0_eq : (box21995_12_gram46_right.bind (run row21995Orientation.signs 8 0x71327120321070327385325021505310)) = box21995_12_gram54_run0 := by decide +kernel

private theorem box21995_12_gram54_run : box21995_12_gram46_right.bind (run row21995Orientation.signs 8 0x71327120321070327385325021505310) = box21995_12_gram54_run0 :=
  box21995_12_gram54_run0_eq

private def box21995_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram54_run0 0 0 1 11 (76395330172830) false).map Grid.toRows)
private def box21995_12_gram54_left : Option (Grid 12) := box21995_12_gram54_leftRows.map Grid.ofRows
private theorem box21995_12_gram54_left_eq : splitChild? row21995Orientation.signs box21995_12_gram54_run0 0 0 1 11 (76395330172830) false = box21995_12_gram54_left := by decide +kernel

private def box21995_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram54_run0 0 0 1 11 (76395330172830) true).map Grid.toRows)
private def box21995_12_gram54_right : Option (Grid 12) := box21995_12_gram54_rightRows.map Grid.ofRows
private theorem box21995_12_gram54_right_eq : splitChild? row21995Orientation.signs box21995_12_gram54_run0 0 0 1 11 (76395330172830) true = box21995_12_gram54_right := by decide +kernel

private def box21995_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram54_left.bind (run row21995Orientation.signs 9 0x9083a1b8a18798b3b310a8b78053b781b051))).map Grid.toRows)
private def box21995_12_gram55_run0 : Option (Grid 12) := box21995_12_gram55_run0Rows.map Grid.ofRows
private theorem box21995_12_gram55_run0_eq : (box21995_12_gram54_left.bind (run row21995Orientation.signs 9 0x9083a1b8a18798b3b310a8b78053b781b051)) = box21995_12_gram55_run0 := by decide +kernel

private theorem box21995_12_gram55_run : box21995_12_gram54_left.bind (run row21995Orientation.signs 9 0x9083a1b8a18798b3b310a8b78053b781b051) = box21995_12_gram55_run0 :=
  box21995_12_gram55_run0_eq

private def box21995_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram55_run0 0 0 0 5 (181738590257781) false).map Grid.toRows)
private def box21995_12_gram55_left : Option (Grid 12) := box21995_12_gram55_leftRows.map Grid.ofRows
private theorem box21995_12_gram55_left_eq : splitChild? row21995Orientation.signs box21995_12_gram55_run0 0 0 0 5 (181738590257781) false = box21995_12_gram55_left := by decide +kernel

private def box21995_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram55_run0 0 0 0 5 (181738590257781) true).map Grid.toRows)
private def box21995_12_gram55_right : Option (Grid 12) := box21995_12_gram55_rightRows.map Grid.ofRows
private theorem box21995_12_gram55_right_eq : splitChild? row21995Orientation.signs box21995_12_gram55_run0 0 0 0 5 (181738590257781) true = box21995_12_gram55_right := by decide +kernel

private def box21995_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram55_left.bind (run row21995Orientation.signs 29 0xb261b621b64061a4a6b140b1b4a161a4a164a6b061b0b6909083a0b1a1b8a8b7a16498b3b781a6b061b0b690b310a0b27132a0b1b251b0512150))).map Grid.toRows)
private def box21995_12_gram56_run0 : Option (Grid 12) := box21995_12_gram56_run0Rows.map Grid.ofRows
private theorem box21995_12_gram56_run0_eq : (box21995_12_gram55_left.bind (run row21995Orientation.signs 29 0xb261b621b64061a4a6b140b1b4a161a4a164a6b061b0b6909083a0b1a1b8a8b7a16498b3b781a6b061b0b690b310a0b27132a0b1b251b0512150)) = box21995_12_gram56_run0 := by decide +kernel

private theorem box21995_12_gram56_run : box21995_12_gram55_left.bind (run row21995Orientation.signs 29 0xb261b621b64061a4a6b140b1b4a161a4a164a6b061b0b6909083a0b1a1b8a8b7a16498b3b781a6b061b0b690b310a0b27132a0b1b251b0512150) = box21995_12_gram56_run0 :=
  box21995_12_gram56_run0_eq

def box21995_12_gram56 : Tree 12 := .close 29 0xb261b621b64061a4a6b140b1b4a161a4a164a6b061b0b6909083a0b1a1b8a8b7a16498b3b781a6b061b0b690b310a0b27132a0b1b251b0512150
private theorem box21995_12_gram56_checked : box21995_12_gram56.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram56_run (by decide +kernel)

private def box21995_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram55_right.bind (run row21995Orientation.signs 32 0xb261b621b64061a4a6b140b1b4a1b690b46061a4a1649083a6b061b0b690a1b898b39083a832a2b1a0b1b3103210a3b8a1b898b382538053a8b2a3b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_12_gram57_run0 : Option (Grid 12) := box21995_12_gram57_run0Rows.map Grid.ofRows
private theorem box21995_12_gram57_run0_eq : (box21995_12_gram55_right.bind (run row21995Orientation.signs 32 0xb261b621b64061a4a6b140b1b4a1b690b46061a4a1649083a6b061b0b690a1b898b39083a832a2b1a0b1b3103210a3b8a1b898b382538053a8b2a3b2a0b2b351b251b05121505310)) = box21995_12_gram57_run0 := by decide +kernel

private def box21995_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram57_run0.bind (run row21995Orientation.signs 4 0xb261b621b64061a4))).map Grid.toRows)
private def box21995_12_gram57_run32 : Option (Grid 12) := box21995_12_gram57_run32Rows.map Grid.ofRows
private theorem box21995_12_gram57_run32_eq : (box21995_12_gram57_run0.bind (run row21995Orientation.signs 4 0xb261b621b64061a4)) = box21995_12_gram57_run32 := by decide +kernel

private theorem box21995_12_gram57_run : box21995_12_gram55_right.bind (run row21995Orientation.signs 36 0xb261b621b64061a4a6b140b1b4a1b690b46061a4a1649083a6b061b0b690a1b898b39083a832a2b1a0b1b3103210a3b8a1b898b382538053a8b2a3b2a0b2b351b251b05121505310) = box21995_12_gram57_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb261b621b64061a4a6b140b1b4a1b690b46061a4a1649083a6b061b0b690a1b898b39083a832a2b1a0b1b3103210a3b8a1b898b382538053a8b2a3b2a0b2b351b251b05121505310 box21995_12_gram57_run0_eq (box21995_12_gram57_run32_eq)

def box21995_12_gram57 : Tree 12 := .close 36 0xb261b621b64061a4a6b140b1b4a1b690b46061a4a1649083a6b061b0b690a1b898b39083a832a2b1a0b1b3103210a3b8a1b898b382538053a8b2a3b2a0b2b351b251b05121505310
private theorem box21995_12_gram57_checked : box21995_12_gram57.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram57_run (by decide +kernel)

def box21995_12_gram55 : Tree 12 := .split 9 0x9083a1b8a18798b3b310a8b78053b781b051 0 5 (181738590257781) box21995_12_gram56 box21995_12_gram57
private theorem box21995_12_gram55_checked : box21995_12_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram54_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram55_run box21995_12_gram55_left_eq box21995_12_gram55_right_eq box21995_12_gram56_checked box21995_12_gram57_checked

private def box21995_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram54_right.bind (run row21995Orientation.signs 2 0x825385b1))).map Grid.toRows)
private def box21995_12_gram58_run0 : Option (Grid 12) := box21995_12_gram58_run0Rows.map Grid.ofRows
private theorem box21995_12_gram58_run0_eq : (box21995_12_gram54_right.bind (run row21995Orientation.signs 2 0x825385b1)) = box21995_12_gram58_run0 := by decide +kernel

private theorem box21995_12_gram58_run : box21995_12_gram54_right.bind (run row21995Orientation.signs 2 0x825385b1) = box21995_12_gram58_run0 :=
  box21995_12_gram58_run0_eq

private def box21995_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram58_run0 0 0 0 5 (181738590257781) false).map Grid.toRows)
private def box21995_12_gram58_left : Option (Grid 12) := box21995_12_gram58_leftRows.map Grid.ofRows
private theorem box21995_12_gram58_left_eq : splitChild? row21995Orientation.signs box21995_12_gram58_run0 0 0 0 5 (181738590257781) false = box21995_12_gram58_left := by decide +kernel

private def box21995_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram58_run0 0 0 0 5 (181738590257781) true).map Grid.toRows)
private def box21995_12_gram58_right : Option (Grid 12) := box21995_12_gram58_rightRows.map Grid.ofRows
private theorem box21995_12_gram58_right_eq : splitChild? row21995Orientation.signs box21995_12_gram58_run0 0 0 0 5 (181738590257781) true = box21995_12_gram58_right := by decide +kernel

private def box21995_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram58_left.bind (run row21995Orientation.signs 32 0x21b5b26442b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16484b140b1b4a184918451a6b0b460946084a7a16474b154b1a0b140b1b4a1a6b091b061b0b690b460a1b8a8b7a1649083a0b1b781a6b061b0b690a1b8a8b7a1b598b39083a5327132a2b1a0b1b7817120b3103210a1b8a18798b3a8b2a3b2a0b2713282b180b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram59_run0 : Option (Grid 12) := box21995_12_gram59_run0Rows.map Grid.ofRows
private theorem box21995_12_gram59_run0_eq : (box21995_12_gram58_left.bind (run row21995Orientation.signs 32 0x21b5b26442b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16484b140b1b4a184918451a6b0b460946084a7a16474b154b1a0b140b1b4a1a6b091b061b0b690b460a1b8a8b7a1649083a0b1b781a6b061b0b690a1b8a8b7a1b598b39083a5327132a2b1a0b1b7817120b3103210a1b8a18798b3a8b2a3b2a0b2713282b180b1b351b251b051325021505310)) = box21995_12_gram59_run0 := by decide +kernel

private def box21995_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram59_run0.bind (run row21995Orientation.signs 32 0x21b5b26442b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16484b140b1b4a184918451a6b0b460946084a7a16474b154b1a0b140b1b4a1a6b091b061b0b690b460a1b8a8b7a1649083a0b1))).map Grid.toRows)
private def box21995_12_gram59_run32 : Option (Grid 12) := box21995_12_gram59_run32Rows.map Grid.ofRows
private theorem box21995_12_gram59_run32_eq : (box21995_12_gram59_run0.bind (run row21995Orientation.signs 32 0x21b5b26442b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16484b140b1b4a184918451a6b0b460946084a7a16474b154b1a0b140b1b4a1a6b091b061b0b690b460a1b8a8b7a1649083a0b1)) = box21995_12_gram59_run32 := by decide +kernel

private def box21995_12_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram59_run32.bind (run row21995Orientation.signs 8 0x21b5b26442b1b481b460b64084ba40b1))).map Grid.toRows)
private def box21995_12_gram59_run64 : Option (Grid 12) := box21995_12_gram59_run64Rows.map Grid.ofRows
private theorem box21995_12_gram59_run64_eq : (box21995_12_gram59_run32.bind (run row21995Orientation.signs 8 0x21b5b26442b1b481b460b64084ba40b1)) = box21995_12_gram59_run64 := by decide +kernel

private theorem box21995_12_gram59_run : box21995_12_gram58_left.bind (run row21995Orientation.signs 72 0x21b5b26442b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16484b140b1b4a184918451a6b0b460946084a7a16474b154b1a0b140b1b4a1a6b091b061b0b690b460a1b8a8b7a1649083a0b1b781a6b061b0b690a1b8a8b7a1b598b39083a5327132a2b1a0b1b7817120b3103210a1b8a18798b3a8b2a3b2a0b2713282b180b1b351b251b051325021505310) = box21995_12_gram59_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0x21b5b26442b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16484b140b1b4a184918451a6b0b460946084a7a16474b154b1a0b140b1b4a1a6b091b061b0b690b460a1b8a8b7a1649083a0b1b781a6b061b0b690a1b8a8b7a1b598b39083a5327132a2b1a0b1b7817120b3103210a1b8a18798b3a8b2a3b2a0b2713282b180b1b351b251b051325021505310 box21995_12_gram59_run0_eq (run_from_eq row21995Orientation.signs 32 8 0x21b5b26442b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16484b140b1b4a184918451a6b0b460946084a7a16474b154b1a0b140b1b4a1a6b091b061b0b690b460a1b8a8b7a1649083a0b1 box21995_12_gram59_run32_eq (box21995_12_gram59_run64_eq))

def box21995_12_gram59 : Tree 12 := .close 72 0x21b5b26442b1b481b460b64084ba40b1b481b46084ba40b1b4a1b460a16484b140b1b4a184918451a6b0b460946084a7a16474b154b1a0b140b1b4a1a6b091b061b0b690b460a1b8a8b7a1649083a0b1b781a6b061b0b690a1b8a8b7a1b598b39083a5327132a2b1a0b1b7817120b3103210a1b8a18798b3a8b2a3b2a0b2713282b180b1b351b251b051325021505310
private theorem box21995_12_gram59_checked : box21995_12_gram59.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram59_run (by decide +kernel)

private def box21995_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram58_right.bind (run row21995Orientation.signs 32 0xb261b62161a4a6b161a4a164a6b0a1b8a8b1a0b161b0b690a1b8a8b7a1649083b781a6b061b0b69098b390837132a0b1b3103210a1b8a18798b38053a8b2a0b27132b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram60_run0 : Option (Grid 12) := box21995_12_gram60_run0Rows.map Grid.ofRows
private theorem box21995_12_gram60_run0_eq : (box21995_12_gram58_right.bind (run row21995Orientation.signs 32 0xb261b62161a4a6b161a4a164a6b0a1b8a8b1a0b161b0b690a1b8a8b7a1649083b781a6b061b0b69098b390837132a0b1b3103210a1b8a18798b38053a8b2a0b27132b351b251b051325021505310)) = box21995_12_gram60_run0 := by decide +kernel

private def box21995_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram60_run0.bind (run row21995Orientation.signs 7 0xb261b62161a4a6b161a4a164a6b0))).map Grid.toRows)
private def box21995_12_gram60_run32 : Option (Grid 12) := box21995_12_gram60_run32Rows.map Grid.ofRows
private theorem box21995_12_gram60_run32_eq : (box21995_12_gram60_run0.bind (run row21995Orientation.signs 7 0xb261b62161a4a6b161a4a164a6b0)) = box21995_12_gram60_run32 := by decide +kernel

private theorem box21995_12_gram60_run : box21995_12_gram58_right.bind (run row21995Orientation.signs 39 0xb261b62161a4a6b161a4a164a6b0a1b8a8b1a0b161b0b690a1b8a8b7a1649083b781a6b061b0b69098b390837132a0b1b3103210a1b8a18798b38053a8b2a0b27132b351b251b051325021505310) = box21995_12_gram60_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0xb261b62161a4a6b161a4a164a6b0a1b8a8b1a0b161b0b690a1b8a8b7a1649083b781a6b061b0b69098b390837132a0b1b3103210a1b8a18798b38053a8b2a0b27132b351b251b051325021505310 box21995_12_gram60_run0_eq (box21995_12_gram60_run32_eq)

def box21995_12_gram60 : Tree 12 := .close 39 0xb261b62161a4a6b161a4a164a6b0a1b8a8b1a0b161b0b690a1b8a8b7a1649083b781a6b061b0b69098b390837132a0b1b3103210a1b8a18798b38053a8b2a0b27132b351b251b051325021505310
private theorem box21995_12_gram60_checked : box21995_12_gram60.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram60_run (by decide +kernel)

def box21995_12_gram58 : Tree 12 := .split 2 0x825385b1 0 5 (181738590257781) box21995_12_gram59 box21995_12_gram60
private theorem box21995_12_gram58_checked : box21995_12_gram58.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram58_run box21995_12_gram58_left_eq box21995_12_gram58_right_eq box21995_12_gram59_checked box21995_12_gram60_checked

def box21995_12_gram54 : Tree 12 := .split 8 0x71327120321070327385325021505310 1 11 (76395330172830) box21995_12_gram55 box21995_12_gram58
private theorem box21995_12_gram54_checked : box21995_12_gram54.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram54_run box21995_12_gram54_left_eq box21995_12_gram54_right_eq box21995_12_gram55_checked box21995_12_gram58_checked

def box21995_12_gram46 : Tree 12 := .split 3 0xb720b251b051 0 5 (176368198323610) box21995_12_gram47 box21995_12_gram54
theorem box21995_12_gram46_checked : box21995_12_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram46_run box21995_12_gram46_left_eq box21995_12_gram46_right_eq box21995_12_gram47_checked box21995_12_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
