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
private def box21995_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram55_left.bind (run row21995Orientation.signs 19 0x7132213071203210a8b7b7812130712070537132321073852130b7203210b251b05121505310))).map Grid.toRows)
private def box21995_11_gram56_run0 : Option (Grid 12) := box21995_11_gram56_run0Rows.map Grid.ofRows
private theorem box21995_11_gram56_run0_eq : (box21995_11_gram55_left.bind (run row21995Orientation.signs 19 0x7132213071203210a8b7b7812130712070537132321073852130b7203210b251b05121505310)) = box21995_11_gram56_run0 := by decide +kernel

private theorem box21995_11_gram56_run : box21995_11_gram55_left.bind (run row21995Orientation.signs 19 0x7132213071203210a8b7b7812130712070537132321073852130b7203210b251b05121505310) = box21995_11_gram56_run0 :=
  box21995_11_gram56_run0_eq

private def box21995_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram56_run0 0 0 1 11 (87066100680973) false).map Grid.toRows)
private def box21995_11_gram56_left : Option (Grid 12) := box21995_11_gram56_leftRows.map Grid.ofRows
private theorem box21995_11_gram56_left_eq : splitChild? row21995Orientation.signs box21995_11_gram56_run0 0 0 1 11 (87066100680973) false = box21995_11_gram56_left := by decide +kernel

private def box21995_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram56_run0 0 0 1 11 (87066100680973) true).map Grid.toRows)
private def box21995_11_gram56_right : Option (Grid 12) := box21995_11_gram56_rightRows.map Grid.ofRows
private theorem box21995_11_gram56_right_eq : splitChild? row21995Orientation.signs box21995_11_gram56_run0 0 0 1 11 (87066100680973) true = box21995_11_gram56_right := by decide +kernel

private def box21995_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram56_left.bind (run row21995Orientation.signs 32 0xa0b17385a1647532a6b0a0b1a0877385a16470537532a6b0a0b1a1b8a8b7a164b732a6b0a0b1a1b8a8b77385a164b7327532a6b0a08773857532a8b77385705361b2a0b2b7327532b690b310b210a187738582538053753285b1b781b251b051))).map Grid.toRows)
private def box21995_11_gram57_run0 : Option (Grid 12) := box21995_11_gram57_run0Rows.map Grid.ofRows
private theorem box21995_11_gram57_run0_eq : (box21995_11_gram56_left.bind (run row21995Orientation.signs 32 0xa0b17385a1647532a6b0a0b1a0877385a16470537532a6b0a0b1a1b8a8b7a164b732a6b0a0b1a1b8a8b77385a164b7327532a6b0a08773857532a8b77385705361b2a0b2b7327532b690b310b210a187738582538053753285b1b781b251b051)) = box21995_11_gram57_run0 := by decide +kernel

private def box21995_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram57_run0.bind (run row21995Orientation.signs 16 0xa0b17385a1647532a6b0a0b1a0877385a16470537532a6b0a0b1a1b8a8b7a164))).map Grid.toRows)
private def box21995_11_gram57_run32 : Option (Grid 12) := box21995_11_gram57_run32Rows.map Grid.ofRows
private theorem box21995_11_gram57_run32_eq : (box21995_11_gram57_run0.bind (run row21995Orientation.signs 16 0xa0b17385a1647532a6b0a0b1a0877385a16470537532a6b0a0b1a1b8a8b7a164)) = box21995_11_gram57_run32 := by decide +kernel

private theorem box21995_11_gram57_run : box21995_11_gram56_left.bind (run row21995Orientation.signs 48 0xa0b17385a1647532a6b0a0b1a0877385a16470537532a6b0a0b1a1b8a8b7a164b732a6b0a0b1a1b8a8b77385a164b7327532a6b0a08773857532a8b77385705361b2a0b2b7327532b690b310b210a187738582538053753285b1b781b251b051) = box21995_11_gram57_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xa0b17385a1647532a6b0a0b1a0877385a16470537532a6b0a0b1a1b8a8b7a164b732a6b0a0b1a1b8a8b77385a164b7327532a6b0a08773857532a8b77385705361b2a0b2b7327532b690b310b210a187738582538053753285b1b781b251b051 box21995_11_gram57_run0_eq (box21995_11_gram57_run32_eq)

private def box21995_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram57_run32 0 0 0 5 (170624980428228) false).map Grid.toRows)
private def box21995_11_gram57_left : Option (Grid 12) := box21995_11_gram57_leftRows.map Grid.ofRows
private theorem box21995_11_gram57_left_eq : splitChild? row21995Orientation.signs box21995_11_gram57_run32 0 0 0 5 (170624980428228) false = box21995_11_gram57_left := by decide +kernel

private def box21995_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram57_run32 0 0 0 5 (170624980428228) true).map Grid.toRows)
private def box21995_11_gram57_right : Option (Grid 12) := box21995_11_gram57_rightRows.map Grid.ofRows
private theorem box21995_11_gram57_right_eq : splitChild? row21995Orientation.signs box21995_11_gram57_run32 0 0 0 5 (170624980428228) true = box21995_11_gram57_right := by decide +kernel

private def box21995_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram57_left.bind (run row21995Orientation.signs 32 0xa0727032a2b1a0b1a271b251b051502121307120321071baa1b87385a16461b2b73275328132a8b185b1a2b182b1b251b321a6b0b690213053203210a087738580537053a8b27532813282b1a0b1b251b05121505310))).map Grid.toRows)
private def box21995_11_gram58_run0 : Option (Grid 12) := box21995_11_gram58_run0Rows.map Grid.ofRows
private theorem box21995_11_gram58_run0_eq : (box21995_11_gram57_left.bind (run row21995Orientation.signs 32 0xa0727032a2b1a0b1a271b251b051502121307120321071baa1b87385a16461b2b73275328132a8b185b1a2b182b1b251b321a6b0b690213053203210a087738580537053a8b27532813282b1a0b1b251b05121505310)) = box21995_11_gram58_run0 := by decide +kernel

private def box21995_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram58_run0.bind (run row21995Orientation.signs 11 0xa0727032a2b1a0b1a271b251b0515021213071203210))).map Grid.toRows)
private def box21995_11_gram58_run32 : Option (Grid 12) := box21995_11_gram58_run32Rows.map Grid.ofRows
private theorem box21995_11_gram58_run32_eq : (box21995_11_gram58_run0.bind (run row21995Orientation.signs 11 0xa0727032a2b1a0b1a271b251b0515021213071203210)) = box21995_11_gram58_run32 := by decide +kernel

private theorem box21995_11_gram58_run : box21995_11_gram57_left.bind (run row21995Orientation.signs 43 0xa0727032a2b1a0b1a271b251b051502121307120321071baa1b87385a16461b2b73275328132a8b185b1a2b182b1b251b321a6b0b690213053203210a087738580537053a8b27532813282b1a0b1b251b05121505310) = box21995_11_gram58_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xa0727032a2b1a0b1a271b251b051502121307120321071baa1b87385a16461b2b73275328132a8b185b1a2b182b1b251b321a6b0b690213053203210a087738580537053a8b27532813282b1a0b1b251b05121505310 box21995_11_gram58_run0_eq (box21995_11_gram58_run32_eq)

def box21995_11_gram58 : Tree 12 := .close 43 0xa0727032a2b1a0b1a271b251b051502121307120321071baa1b87385a16461b2b73275328132a8b185b1a2b182b1b251b321a6b0b690213053203210a087738580537053a8b27532813282b1a0b1b251b05121505310
private theorem box21995_11_gram58_checked : box21995_11_gram58.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram58_run (by decide +kernel)

private def box21995_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram57_right.bind (run row21995Orientation.signs 32 0xa732a2b1a271b261b621a321b69021307120321071baa287738561a4a1649083825361b2b7327532a8b185b1b251a6b0b69021303210a3b8a1b8a0877385a16498b390838153805370527532a8b185b1a0b1a6b02130b3103210a0877385a16498b38153805361b2b351b251b051a6b021505310))).map Grid.toRows)
private def box21995_11_gram59_run0 : Option (Grid 12) := box21995_11_gram59_run0Rows.map Grid.ofRows
private theorem box21995_11_gram59_run0_eq : (box21995_11_gram57_right.bind (run row21995Orientation.signs 32 0xa732a2b1a271b261b621a321b69021307120321071baa287738561a4a1649083825361b2b7327532a8b185b1b251a6b0b69021303210a3b8a1b8a0877385a16498b390838153805370527532a8b185b1a0b1a6b02130b3103210a0877385a16498b38153805361b2b351b251b051a6b021505310)) = box21995_11_gram59_run0 := by decide +kernel

private def box21995_11_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram59_run0.bind (run row21995Orientation.signs 26 0xa732a2b1a271b261b621a321b69021307120321071baa287738561a4a1649083825361b2b7327532a8b185b1b251a6b0b6902130))).map Grid.toRows)
private def box21995_11_gram59_run32 : Option (Grid 12) := box21995_11_gram59_run32Rows.map Grid.ofRows
private theorem box21995_11_gram59_run32_eq : (box21995_11_gram59_run0.bind (run row21995Orientation.signs 26 0xa732a2b1a271b261b621a321b69021307120321071baa287738561a4a1649083825361b2b7327532a8b185b1b251a6b0b6902130)) = box21995_11_gram59_run32 := by decide +kernel

private theorem box21995_11_gram59_run : box21995_11_gram57_right.bind (run row21995Orientation.signs 58 0xa732a2b1a271b261b621a321b69021307120321071baa287738561a4a1649083825361b2b7327532a8b185b1b251a6b0b69021303210a3b8a1b8a0877385a16498b390838153805370527532a8b185b1a0b1a6b02130b3103210a0877385a16498b38153805361b2b351b251b051a6b021505310) = box21995_11_gram59_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0xa732a2b1a271b261b621a321b69021307120321071baa287738561a4a1649083825361b2b7327532a8b185b1b251a6b0b69021303210a3b8a1b8a0877385a16498b390838153805370527532a8b185b1a0b1a6b02130b3103210a0877385a16498b38153805361b2b351b251b051a6b021505310 box21995_11_gram59_run0_eq (box21995_11_gram59_run32_eq)

def box21995_11_gram59 : Tree 12 := .close 58 0xa732a2b1a271b261b621a321b69021307120321071baa287738561a4a1649083825361b2b7327532a8b185b1b251a6b0b69021303210a3b8a1b8a0877385a16498b390838153805370527532a8b185b1a0b1a6b02130b3103210a0877385a16498b38153805361b2b351b251b051a6b021505310
private theorem box21995_11_gram59_checked : box21995_11_gram59.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram59_run (by decide +kernel)

def box21995_11_gram57 : Tree 12 := .split 48 0xa0b17385a1647532a6b0a0b1a0877385a16470537532a6b0a0b1a1b8a8b7a164b732a6b0a0b1a1b8a8b77385a164b7327532a6b0a08773857532a8b77385705361b2a0b2b7327532b690b310b210a187738582538053753285b1b781b251b051 0 5 (170624980428228) box21995_11_gram58 box21995_11_gram59
private theorem box21995_11_gram57_checked : box21995_11_gram57.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram57_run box21995_11_gram57_left_eq box21995_11_gram57_right_eq box21995_11_gram58_checked box21995_11_gram59_checked

private def box21995_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram56_right.bind (run row21995Orientation.signs 10 0xb690a8b77385b732753285b1b781b351b251b051))).map Grid.toRows)
private def box21995_11_gram60_run0 : Option (Grid 12) := box21995_11_gram60_run0Rows.map Grid.ofRows
private theorem box21995_11_gram60_run0_eq : (box21995_11_gram56_right.bind (run row21995Orientation.signs 10 0xb690a8b77385b732753285b1b781b351b251b051)) = box21995_11_gram60_run0 := by decide +kernel

private theorem box21995_11_gram60_run : box21995_11_gram56_right.bind (run row21995Orientation.signs 10 0xb690a8b77385b732753285b1b781b351b251b051) = box21995_11_gram60_run0 :=
  box21995_11_gram60_run0_eq

private def box21995_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram60_run0 0 0 0 5 (170624980428228) false).map Grid.toRows)
private def box21995_11_gram60_left : Option (Grid 12) := box21995_11_gram60_leftRows.map Grid.ofRows
private theorem box21995_11_gram60_left_eq : splitChild? row21995Orientation.signs box21995_11_gram60_run0 0 0 0 5 (170624980428228) false = box21995_11_gram60_left := by decide +kernel

private def box21995_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram60_run0 0 0 0 5 (170624980428228) true).map Grid.toRows)
private def box21995_11_gram60_right : Option (Grid 12) := box21995_11_gram60_rightRows.map Grid.ofRows
private theorem box21995_11_gram60_right_eq : splitChild? row21995Orientation.signs box21995_11_gram60_run0 0 0 0 5 (170624980428228) true = box21995_11_gram60_right := by decide +kernel

private def box21995_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram60_left.bind (run row21995Orientation.signs 32 0x21a7a287a18771b5a164825361b27532a8b1a2b1b781a6b0b69021305320321071baa1b8a8b7a187a0877385a16480b39083a8b261b27052b732753285b1b781b251b321a6b0b690213053203210a087738598b380537053a8b2a0b275328132713282b1b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram61_run0 : Option (Grid 12) := box21995_11_gram61_run0Rows.map Grid.ofRows
private theorem box21995_11_gram61_run0_eq : (box21995_11_gram60_left.bind (run row21995Orientation.signs 32 0x21a7a287a18771b5a164825361b27532a8b1a2b1b781a6b0b69021305320321071baa1b8a8b7a187a0877385a16480b39083a8b261b27052b732753285b1b781b251b321a6b0b690213053203210a087738598b380537053a8b2a0b275328132713282b1b351b251b05121505310)) = box21995_11_gram61_run0 := by decide +kernel

private def box21995_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram61_run0.bind (run row21995Orientation.signs 23 0x21a7a287a18771b5a164825361b27532a8b1a2b1b781a6b0b69021305320321071baa1b8a8b7a187a0877385a164))).map Grid.toRows)
private def box21995_11_gram61_run32 : Option (Grid 12) := box21995_11_gram61_run32Rows.map Grid.ofRows
private theorem box21995_11_gram61_run32_eq : (box21995_11_gram61_run0.bind (run row21995Orientation.signs 23 0x21a7a287a18771b5a164825361b27532a8b1a2b1b781a6b0b69021305320321071baa1b8a8b7a187a0877385a164)) = box21995_11_gram61_run32 := by decide +kernel

private theorem box21995_11_gram61_run : box21995_11_gram60_left.bind (run row21995Orientation.signs 55 0x21a7a287a18771b5a164825361b27532a8b1a2b1b781a6b0b69021305320321071baa1b8a8b7a187a0877385a16480b39083a8b261b27052b732753285b1b781b251b321a6b0b690213053203210a087738598b380537053a8b2a0b275328132713282b1b351b251b05121505310) = box21995_11_gram61_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x21a7a287a18771b5a164825361b27532a8b1a2b1b781a6b0b69021305320321071baa1b8a8b7a187a0877385a16480b39083a8b261b27052b732753285b1b781b251b321a6b0b690213053203210a087738598b380537053a8b2a0b275328132713282b1b351b251b05121505310 box21995_11_gram61_run0_eq (box21995_11_gram61_run32_eq)

def box21995_11_gram61 : Tree 12 := .close 55 0x21a7a287a18771b5a164825361b27532a8b1a2b1b781a6b0b69021305320321071baa1b8a8b7a187a0877385a16480b39083a8b261b27052b732753285b1b781b251b321a6b0b690213053203210a087738598b380537053a8b2a0b275328132713282b1b351b251b05121505310
private theorem box21995_11_gram61_checked : box21995_11_gram61.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram61_run (by decide +kernel)

private def box21995_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram60_right.bind (run row21995Orientation.signs 32 0xa175a16475a3a573a37275327132a5b1a2b1a3217321a6b071baa3b8a1b8a287a0877385a16482538153805361b2b7327532a8b185b1a0b1b251a6b0b69021303210a1b8a8b7a0877385a16490838153805361b27052b732753285b1a0b1a6b0b69021303210a8b7a187a0877385a16498b390838153805361b2a0b27052b732753285b1b781b251a6b02130b3103210a8b7a087738598b3815380537053a0b2b73275327132b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram62_run0 : Option (Grid 12) := box21995_11_gram62_run0Rows.map Grid.ofRows
private theorem box21995_11_gram62_run0_eq : (box21995_11_gram60_right.bind (run row21995Orientation.signs 32 0xa175a16475a3a573a37275327132a5b1a2b1a3217321a6b071baa3b8a1b8a287a0877385a16482538153805361b2b7327532a8b185b1a0b1b251a6b0b69021303210a1b8a8b7a0877385a16490838153805361b27052b732753285b1a0b1a6b0b69021303210a8b7a187a0877385a16498b390838153805361b2a0b27052b732753285b1b781b251a6b02130b3103210a8b7a087738598b3815380537053a0b2b73275327132b351b251b05121505310)) = box21995_11_gram62_run0 := by decide +kernel

private def box21995_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram62_run0.bind (run row21995Orientation.signs 32 0xa175a16475a3a573a37275327132a5b1a2b1a3217321a6b071baa3b8a1b8a287a0877385a16482538153805361b2b7327532a8b185b1a0b1b251a6b0b69021303210a1b8a8b7a0877385a16490838153805361b27052b732753285b1a0b1a6b0b69021303210a8b7a187a0877385a164))).map Grid.toRows)
private def box21995_11_gram62_run32 : Option (Grid 12) := box21995_11_gram62_run32Rows.map Grid.ofRows
private theorem box21995_11_gram62_run32_eq : (box21995_11_gram62_run0.bind (run row21995Orientation.signs 32 0xa175a16475a3a573a37275327132a5b1a2b1a3217321a6b071baa3b8a1b8a287a0877385a16482538153805361b2b7327532a8b185b1a0b1b251a6b0b69021303210a1b8a8b7a0877385a16490838153805361b27052b732753285b1a0b1a6b0b69021303210a8b7a187a0877385a164)) = box21995_11_gram62_run32 := by decide +kernel

private def box21995_11_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram62_run32.bind (run row21995Orientation.signs 24 0xa175a16475a3a573a37275327132a5b1a2b1a3217321a6b071baa3b8a1b8a287a0877385a16482538153805361b2b732))).map Grid.toRows)
private def box21995_11_gram62_run64 : Option (Grid 12) := box21995_11_gram62_run64Rows.map Grid.ofRows
private theorem box21995_11_gram62_run64_eq : (box21995_11_gram62_run32.bind (run row21995Orientation.signs 24 0xa175a16475a3a573a37275327132a5b1a2b1a3217321a6b071baa3b8a1b8a287a0877385a16482538153805361b2b732)) = box21995_11_gram62_run64 := by decide +kernel

private theorem box21995_11_gram62_run : box21995_11_gram60_right.bind (run row21995Orientation.signs 88 0xa175a16475a3a573a37275327132a5b1a2b1a3217321a6b071baa3b8a1b8a287a0877385a16482538153805361b2b7327532a8b185b1a0b1b251a6b0b69021303210a1b8a8b7a0877385a16490838153805361b27052b732753285b1a0b1a6b0b69021303210a8b7a187a0877385a16498b390838153805361b2a0b27052b732753285b1b781b251a6b02130b3103210a8b7a087738598b3815380537053a0b2b73275327132b351b251b05121505310) = box21995_11_gram62_run64 :=
  run_from_eq row21995Orientation.signs 32 56 0xa175a16475a3a573a37275327132a5b1a2b1a3217321a6b071baa3b8a1b8a287a0877385a16482538153805361b2b7327532a8b185b1a0b1b251a6b0b69021303210a1b8a8b7a0877385a16490838153805361b27052b732753285b1a0b1a6b0b69021303210a8b7a187a0877385a16498b390838153805361b2a0b27052b732753285b1b781b251a6b02130b3103210a8b7a087738598b3815380537053a0b2b73275327132b351b251b05121505310 box21995_11_gram62_run0_eq (run_from_eq row21995Orientation.signs 32 24 0xa175a16475a3a573a37275327132a5b1a2b1a3217321a6b071baa3b8a1b8a287a0877385a16482538153805361b2b7327532a8b185b1a0b1b251a6b0b69021303210a1b8a8b7a0877385a16490838153805361b27052b732753285b1a0b1a6b0b69021303210a8b7a187a0877385a164 box21995_11_gram62_run32_eq (box21995_11_gram62_run64_eq))

def box21995_11_gram62 : Tree 12 := .close 88 0xa175a16475a3a573a37275327132a5b1a2b1a3217321a6b071baa3b8a1b8a287a0877385a16482538153805361b2b7327532a8b185b1a0b1b251a6b0b69021303210a1b8a8b7a0877385a16490838153805361b27052b732753285b1a0b1a6b0b69021303210a8b7a187a0877385a16498b390838153805361b2a0b27052b732753285b1b781b251a6b02130b3103210a8b7a087738598b3815380537053a0b2b73275327132b351b251b05121505310
private theorem box21995_11_gram62_checked : box21995_11_gram62.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram62_run (by decide +kernel)

def box21995_11_gram60 : Tree 12 := .split 10 0xb690a8b77385b732753285b1b781b351b251b051 0 5 (170624980428228) box21995_11_gram61 box21995_11_gram62
private theorem box21995_11_gram60_checked : box21995_11_gram60.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram60_run box21995_11_gram60_left_eq box21995_11_gram60_right_eq box21995_11_gram61_checked box21995_11_gram62_checked

def box21995_11_gram56 : Tree 12 := .split 19 0x7132213071203210a8b7b7812130712070537132321073852130b7203210b251b05121505310 1 11 (87066100680973) box21995_11_gram57 box21995_11_gram60
theorem box21995_11_gram56_checked : box21995_11_gram56.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram56_run box21995_11_gram56_left_eq box21995_11_gram56_right_eq box21995_11_gram57_checked box21995_11_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
