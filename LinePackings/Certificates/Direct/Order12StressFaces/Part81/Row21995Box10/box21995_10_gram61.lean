module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_10_gram61_run : box21995_10_gram60_left.bind (run row21995Orientation.signs 0 0x0) = box21995_10_gram60_left :=
  run_from_zero row21995Orientation.signs 0 box21995_10_gram60_left

private def box21995_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram60_left 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box21995_10_gram61_left : Option (Grid 12) := box21995_10_gram61_leftRows.map Grid.ofRows
private theorem box21995_10_gram61_left_eq : splitChild? row21995Orientation.signs box21995_10_gram60_left 0 0 0 5 (197108018355788) false = box21995_10_gram61_left := by decide +kernel

private def box21995_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram60_left 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box21995_10_gram61_right : Option (Grid 12) := box21995_10_gram61_rightRows.map Grid.ofRows
private theorem box21995_10_gram61_right_eq : splitChild? row21995Orientation.signs box21995_10_gram60_left 0 0 0 5 (197108018355788) true = box21995_10_gram61_right := by decide +kernel

private def box21995_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram61_left.bind (run row21995Orientation.signs 4 0x3210805321505310))).map Grid.toRows)
private def box21995_10_gram62_run0 : Option (Grid 12) := box21995_10_gram62_run0Rows.map Grid.ofRows
private theorem box21995_10_gram62_run0_eq : (box21995_10_gram61_left.bind (run row21995Orientation.signs 4 0x3210805321505310)) = box21995_10_gram62_run0 := by decide +kernel

private theorem box21995_10_gram62_run : box21995_10_gram61_left.bind (run row21995Orientation.signs 4 0x3210805321505310) = box21995_10_gram62_run0 :=
  box21995_10_gram62_run0_eq

private def box21995_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram62_run0 0 0 1 11 (75345417407991) false).map Grid.toRows)
private def box21995_10_gram62_left : Option (Grid 12) := box21995_10_gram62_leftRows.map Grid.ofRows
private theorem box21995_10_gram62_left_eq : splitChild? row21995Orientation.signs box21995_10_gram62_run0 0 0 1 11 (75345417407991) false = box21995_10_gram62_left := by decide +kernel

private def box21995_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram62_run0 0 0 1 11 (75345417407991) true).map Grid.toRows)
private def box21995_10_gram62_right : Option (Grid 12) := box21995_10_gram62_rightRows.map Grid.ofRows
private theorem box21995_10_gram62_right_eq : splitChild? row21995Orientation.signs box21995_10_gram62_run0 0 0 1 11 (75345417407991) true = box21995_10_gram62_right := by decide +kernel

private def box21995_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram62_left.bind (run row21995Orientation.signs 32 0xb164b48161b0b69084ba9083a8b1b481b460984084baa854a53284b154b140b1845194b0a3b0b4a0b460946084ba849354b1a2b1a0b140b143b0b4a0b4609460a16440b1a6b0b4a0a0b1a164a6b0b460a0b161b0b690a1b89083a13298b3a5b3a2b3a3b2b310a3b8a8b2a0b280b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram63_run0 : Option (Grid 12) := box21995_10_gram63_run0Rows.map Grid.ofRows
private theorem box21995_10_gram63_run0_eq : (box21995_10_gram62_left.bind (run row21995Orientation.signs 32 0xb164b48161b0b69084ba9083a8b1b481b460984084baa854a53284b154b140b1845194b0a3b0b4a0b460946084ba849354b1a2b1a0b140b143b0b4a0b4609460a16440b1a6b0b4a0a0b1a164a6b0b460a0b161b0b690a1b89083a13298b3a5b3a2b3a3b2b310a3b8a8b2a0b280b1b351b251b051)) = box21995_10_gram63_run0 := by decide +kernel

private def box21995_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram63_run0.bind (run row21995Orientation.signs 26 0xb164b48161b0b69084ba9083a8b1b481b460984084baa854a53284b154b140b1845194b0a3b0b4a0b460946084ba849354b1a2b1))).map Grid.toRows)
private def box21995_10_gram63_run32 : Option (Grid 12) := box21995_10_gram63_run32Rows.map Grid.ofRows
private theorem box21995_10_gram63_run32_eq : (box21995_10_gram63_run0.bind (run row21995Orientation.signs 26 0xb164b48161b0b69084ba9083a8b1b481b460984084baa854a53284b154b140b1845194b0a3b0b4a0b460946084ba849354b1a2b1)) = box21995_10_gram63_run32 := by decide +kernel

private theorem box21995_10_gram63_run : box21995_10_gram62_left.bind (run row21995Orientation.signs 58 0xb164b48161b0b69084ba9083a8b1b481b460984084baa854a53284b154b140b1845194b0a3b0b4a0b460946084ba849354b1a2b1a0b140b143b0b4a0b4609460a16440b1a6b0b4a0a0b1a164a6b0b460a0b161b0b690a1b89083a13298b3a5b3a2b3a3b2b310a3b8a8b2a0b280b1b351b251b051) = box21995_10_gram63_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0xb164b48161b0b69084ba9083a8b1b481b460984084baa854a53284b154b140b1845194b0a3b0b4a0b460946084ba849354b1a2b1a0b140b143b0b4a0b4609460a16440b1a6b0b4a0a0b1a164a6b0b460a0b161b0b690a1b89083a13298b3a5b3a2b3a3b2b310a3b8a8b2a0b280b1b351b251b051 box21995_10_gram63_run0_eq (box21995_10_gram63_run32_eq)

def box21995_10_gram63 : Tree 12 := .close 58 0xb164b48161b0b69084ba9083a8b1b481b460984084baa854a53284b154b140b1845194b0a3b0b4a0b460946084ba849354b1a2b1a0b140b143b0b4a0b4609460a16440b1a6b0b4a0a0b1a164a6b0b460a0b161b0b690a1b89083a13298b3a5b3a2b3a3b2b310a3b8a8b2a0b280b1b351b251b051
private theorem box21995_10_gram63_checked : box21995_10_gram63.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram63_run (by decide +kernel)

private def box21995_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram62_right.bind (run row21995Orientation.signs 9 0xa3b898b3b310a8b2a3b285b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram64_run0 : Option (Grid 12) := box21995_10_gram64_run0Rows.map Grid.ofRows
private theorem box21995_10_gram64_run0_eq : (box21995_10_gram62_right.bind (run row21995Orientation.signs 9 0xa3b898b3b310a8b2a3b285b1b351b251b051)) = box21995_10_gram64_run0 := by decide +kernel

private theorem box21995_10_gram64_run : box21995_10_gram62_right.bind (run row21995Orientation.signs 9 0xa3b898b3b310a8b2a3b285b1b351b251b051) = box21995_10_gram64_run0 :=
  box21995_10_gram64_run0_eq

private def box21995_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram64_run0 0 0 0 5 (191736188476295) false).map Grid.toRows)
private def box21995_10_gram64_left : Option (Grid 12) := box21995_10_gram64_leftRows.map Grid.ofRows
private theorem box21995_10_gram64_left_eq : splitChild? row21995Orientation.signs box21995_10_gram64_run0 0 0 0 5 (191736188476295) false = box21995_10_gram64_left := by decide +kernel

private def box21995_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram64_run0 0 0 0 5 (191736188476295) true).map Grid.toRows)
private def box21995_10_gram64_right : Option (Grid 12) := box21995_10_gram64_rightRows.map Grid.ofRows
private theorem box21995_10_gram64_right_eq : splitChild? row21995Orientation.signs box21995_10_gram64_run0 0 0 0 5 (191736188476295) true = box21995_10_gram64_right := by decide +kernel

private def box21995_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram64_left.bind (run row21995Orientation.signs 32 0x219691a461a4a16492a39283a6b1b6909460a3b8a1b861a4a1649083a8b140b1b4a1a6b091b061b0b690b4909460a1b8a16498b3a0b390838253a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram65_run0 : Option (Grid 12) := box21995_10_gram65_run0Rows.map Grid.ofRows
private theorem box21995_10_gram65_run0_eq : (box21995_10_gram64_left.bind (run row21995Orientation.signs 32 0x219691a461a4a16492a39283a6b1b6909460a3b8a1b861a4a1649083a8b140b1b4a1a6b091b061b0b690b4909460a1b8a16498b3a0b390838253a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a0b2b351b251b05121505310)) = box21995_10_gram65_run0 := by decide +kernel

private def box21995_10_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram65_run0.bind (run row21995Orientation.signs 17 0x219691a461a4a16492a39283a6b1b6909460a3b8a1b861a4a1649083a8b140b1b4a1))).map Grid.toRows)
private def box21995_10_gram65_run32 : Option (Grid 12) := box21995_10_gram65_run32Rows.map Grid.ofRows
private theorem box21995_10_gram65_run32_eq : (box21995_10_gram65_run0.bind (run row21995Orientation.signs 17 0x219691a461a4a16492a39283a6b1b6909460a3b8a1b861a4a1649083a8b140b1b4a1)) = box21995_10_gram65_run32 := by decide +kernel

private theorem box21995_10_gram65_run : box21995_10_gram64_left.bind (run row21995Orientation.signs 49 0x219691a461a4a16492a39283a6b1b6909460a3b8a1b861a4a1649083a8b140b1b4a1a6b091b061b0b690b4909460a1b8a16498b3a0b390838253a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a0b2b351b251b05121505310) = box21995_10_gram65_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x219691a461a4a16492a39283a6b1b6909460a3b8a1b861a4a1649083a8b140b1b4a1a6b091b061b0b690b4909460a1b8a16498b3a0b390838253a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a0b2b351b251b05121505310 box21995_10_gram65_run0_eq (box21995_10_gram65_run32_eq)

def box21995_10_gram65 : Tree 12 := .close 49 0x219691a461a4a16492a39283a6b1b6909460a3b8a1b861a4a1649083a8b140b1b4a1a6b091b061b0b690b4909460a1b8a16498b3a0b390838253a8b2a132a6b061b0b690b3103210a3b898b3a2b3a0b3908382538053a0b2b351b251b05121505310
private theorem box21995_10_gram65_checked : box21995_10_gram65.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram65_run (by decide +kernel)

private def box21995_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram64_right.bind (run row21995Orientation.signs 32 0xa872a8b1a271a231823181baa3b8a1b8a1647132a8b1a6b061b0b690a164a0b39083825361b0b690a6907120b3103210a3b8a1b8738598b3a2b3a0b390838053a8b2a0b2a1327032a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram66_run0 : Option (Grid 12) := box21995_10_gram66_run0Rows.map Grid.ofRows
private theorem box21995_10_gram66_run0_eq : (box21995_10_gram64_right.bind (run row21995Orientation.signs 32 0xa872a8b1a271a231823181baa3b8a1b8a1647132a8b1a6b061b0b690a164a0b39083825361b0b690a6907120b3103210a3b8a1b8738598b3a2b3a0b390838053a8b2a0b2a1327032a2b1b351b251b051325021505310)) = box21995_10_gram66_run0 := by decide +kernel

private def box21995_10_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram66_run0.bind (run row21995Orientation.signs 11 0xa872a8b1a271a231823181baa3b8a1b8a1647132a8b1))).map Grid.toRows)
private def box21995_10_gram66_run32 : Option (Grid 12) := box21995_10_gram66_run32Rows.map Grid.ofRows
private theorem box21995_10_gram66_run32_eq : (box21995_10_gram66_run0.bind (run row21995Orientation.signs 11 0xa872a8b1a271a231823181baa3b8a1b8a1647132a8b1)) = box21995_10_gram66_run32 := by decide +kernel

private theorem box21995_10_gram66_run : box21995_10_gram64_right.bind (run row21995Orientation.signs 43 0xa872a8b1a271a231823181baa3b8a1b8a1647132a8b1a6b061b0b690a164a0b39083825361b0b690a6907120b3103210a3b8a1b8738598b3a2b3a0b390838053a8b2a0b2a1327032a2b1b351b251b051325021505310) = box21995_10_gram66_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xa872a8b1a271a231823181baa3b8a1b8a1647132a8b1a6b061b0b690a164a0b39083825361b0b690a6907120b3103210a3b8a1b8738598b3a2b3a0b390838053a8b2a0b2a1327032a2b1b351b251b051325021505310 box21995_10_gram66_run0_eq (box21995_10_gram66_run32_eq)

def box21995_10_gram66 : Tree 12 := .close 43 0xa872a8b1a271a231823181baa3b8a1b8a1647132a8b1a6b061b0b690a164a0b39083825361b0b690a6907120b3103210a3b8a1b8738598b3a2b3a0b390838053a8b2a0b2a1327032a2b1b351b251b051325021505310
private theorem box21995_10_gram66_checked : box21995_10_gram66.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram66_run (by decide +kernel)

def box21995_10_gram64 : Tree 12 := .split 9 0xa3b898b3b310a8b2a3b285b1b351b251b051 0 5 (191736188476295) box21995_10_gram65 box21995_10_gram66
private theorem box21995_10_gram64_checked : box21995_10_gram64.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram62_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram64_run box21995_10_gram64_left_eq box21995_10_gram64_right_eq box21995_10_gram65_checked box21995_10_gram66_checked

def box21995_10_gram62 : Tree 12 := .split 4 0x3210805321505310 1 11 (75345417407991) box21995_10_gram63 box21995_10_gram64
private theorem box21995_10_gram62_checked : box21995_10_gram62.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram61_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram62_run box21995_10_gram62_left_eq box21995_10_gram62_right_eq box21995_10_gram63_checked box21995_10_gram64_checked

private def box21995_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram61_right.bind (run row21995Orientation.signs 10 0xa3b821538053a8b2a3b2b351b251325021505310))).map Grid.toRows)
private def box21995_10_gram67_run0 : Option (Grid 12) := box21995_10_gram67_run0Rows.map Grid.ofRows
private theorem box21995_10_gram67_run0_eq : (box21995_10_gram61_right.bind (run row21995Orientation.signs 10 0xa3b821538053a8b2a3b2b351b251325021505310)) = box21995_10_gram67_run0 := by decide +kernel

private theorem box21995_10_gram67_run : box21995_10_gram61_right.bind (run row21995Orientation.signs 10 0xa3b821538053a8b2a3b2b351b251325021505310) = box21995_10_gram67_run0 :=
  box21995_10_gram67_run0_eq

private def box21995_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram67_run0 0 0 1 11 (75345417407991) false).map Grid.toRows)
private def box21995_10_gram67_left : Option (Grid 12) := box21995_10_gram67_leftRows.map Grid.ofRows
private theorem box21995_10_gram67_left_eq : splitChild? row21995Orientation.signs box21995_10_gram67_run0 0 0 1 11 (75345417407991) false = box21995_10_gram67_left := by decide +kernel

private def box21995_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram67_run0 0 0 1 11 (75345417407991) true).map Grid.toRows)
private def box21995_10_gram67_right : Option (Grid 12) := box21995_10_gram67_rightRows.map Grid.ofRows
private theorem box21995_10_gram67_right_eq : splitChild? row21995Orientation.signs box21995_10_gram67_run0 0 0 1 11 (75345417407991) true = box21995_10_gram67_right := by decide +kernel

private def box21995_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram67_left.bind (run row21995Orientation.signs 32 0x803181baa1b8a194a164a8b194a0a6909460a164a06440b1b4a0a690b460a0b161b0b690a1649083a6b091b061b0b69098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram68_run0 : Option (Grid 12) := box21995_10_gram68_run0Rows.map Grid.ofRows
private theorem box21995_10_gram68_run0_eq : (box21995_10_gram67_left.bind (run row21995Orientation.signs 32 0x803181baa1b8a194a164a8b194a0a6909460a164a06440b1b4a0a690b460a0b161b0b690a1649083a6b091b061b0b69098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051)) = box21995_10_gram68_run0 := by decide +kernel

private def box21995_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram68_run0.bind (run row21995Orientation.signs 6 0x803181baa1b8a194a164a8b1))).map Grid.toRows)
private def box21995_10_gram68_run32 : Option (Grid 12) := box21995_10_gram68_run32Rows.map Grid.ofRows
private theorem box21995_10_gram68_run32_eq : (box21995_10_gram68_run0.bind (run row21995Orientation.signs 6 0x803181baa1b8a194a164a8b1)) = box21995_10_gram68_run32 := by decide +kernel

private theorem box21995_10_gram68_run : box21995_10_gram67_left.bind (run row21995Orientation.signs 38 0x803181baa1b8a194a164a8b194a0a6909460a164a06440b1b4a0a690b460a0b161b0b690a1649083a6b091b061b0b69098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051) = box21995_10_gram68_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0x803181baa1b8a194a164a8b194a0a6909460a164a06440b1b4a0a690b460a0b161b0b690a1649083a6b091b061b0b69098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051 box21995_10_gram68_run0_eq (box21995_10_gram68_run32_eq)

def box21995_10_gram68 : Tree 12 := .close 38 0x803181baa1b8a194a164a8b194a0a6909460a164a06440b1b4a0a690b460a0b161b0b690a1649083a6b091b061b0b69098b39083a0b1b310a1b898b3a8b2a0b2a132a2b180b1b351b251b051
private theorem box21995_10_gram68_checked : box21995_10_gram68.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram67_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram68_run (by decide +kernel)

private def box21995_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram67_right.bind (run row21995Orientation.signs 15 0x40b1b46040b1b690b49094609083a3b898b3b310a8b280b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram69_run0 : Option (Grid 12) := box21995_10_gram69_run0Rows.map Grid.ofRows
private theorem box21995_10_gram69_run0_eq : (box21995_10_gram67_right.bind (run row21995Orientation.signs 15 0x40b1b46040b1b690b49094609083a3b898b3b310a8b280b1b351b251b051)) = box21995_10_gram69_run0 := by decide +kernel

private theorem box21995_10_gram69_run : box21995_10_gram67_right.bind (run row21995Orientation.signs 15 0x40b1b46040b1b690b49094609083a3b898b3b310a8b280b1b351b251b051) = box21995_10_gram69_run0 :=
  box21995_10_gram69_run0_eq

private def box21995_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram69_run0 0 0 0 5 (202479848235281) false).map Grid.toRows)
private def box21995_10_gram69_left : Option (Grid 12) := box21995_10_gram69_leftRows.map Grid.ofRows
private theorem box21995_10_gram69_left_eq : splitChild? row21995Orientation.signs box21995_10_gram69_run0 0 0 0 5 (202479848235281) false = box21995_10_gram69_left := by decide +kernel

private def box21995_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram69_run0 0 0 0 5 (202479848235281) true).map Grid.toRows)
private def box21995_10_gram69_right : Option (Grid 12) := box21995_10_gram69_rightRows.map Grid.ofRows
private theorem box21995_10_gram69_right_eq : splitChild? row21995Orientation.signs box21995_10_gram69_run0 0 0 0 5 (202479848235281) true = box21995_10_gram69_right := by decide +kernel

private def box21995_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram69_left.bind (run row21995Orientation.signs 32 0x61a4a694a6b094b0b4a0b6909460a094a064a0b3908340b1a6b061b0b4a0b690b4909460a3b8a1b898b3a0b390838053a8b2a0b2a132a2b140b1b351b251b051b490b46021505310))).map Grid.toRows)
private def box21995_10_gram70_run0 : Option (Grid 12) := box21995_10_gram70_run0Rows.map Grid.ofRows
private theorem box21995_10_gram70_run0_eq : (box21995_10_gram69_left.bind (run row21995Orientation.signs 32 0x61a4a694a6b094b0b4a0b6909460a094a064a0b3908340b1a6b061b0b4a0b690b4909460a3b8a1b898b3a0b390838053a8b2a0b2a132a2b140b1b351b251b051b490b46021505310)) = box21995_10_gram70_run0 := by decide +kernel

private def box21995_10_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram70_run0.bind (run row21995Orientation.signs 4 0x61a4a694a6b094b0))).map Grid.toRows)
private def box21995_10_gram70_run32 : Option (Grid 12) := box21995_10_gram70_run32Rows.map Grid.ofRows
private theorem box21995_10_gram70_run32_eq : (box21995_10_gram70_run0.bind (run row21995Orientation.signs 4 0x61a4a694a6b094b0)) = box21995_10_gram70_run32 := by decide +kernel

private theorem box21995_10_gram70_run : box21995_10_gram69_left.bind (run row21995Orientation.signs 36 0x61a4a694a6b094b0b4a0b6909460a094a064a0b3908340b1a6b061b0b4a0b690b4909460a3b8a1b898b3a0b390838053a8b2a0b2a132a2b140b1b351b251b051b490b46021505310) = box21995_10_gram70_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x61a4a694a6b094b0b4a0b6909460a094a064a0b3908340b1a6b061b0b4a0b690b4909460a3b8a1b898b3a0b390838053a8b2a0b2a132a2b140b1b351b251b051b490b46021505310 box21995_10_gram70_run0_eq (box21995_10_gram70_run32_eq)

def box21995_10_gram70 : Tree 12 := .close 36 0x61a4a694a6b094b0b4a0b6909460a094a064a0b3908340b1a6b061b0b4a0b690b4909460a3b8a1b898b3a0b390838053a8b2a0b2a132a2b140b1b351b251b051b490b46021505310
private theorem box21995_10_gram70_checked : box21995_10_gram70.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram70_run (by decide +kernel)

private def box21995_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram69_right.bind (run row21995Orientation.signs 32 0xa490a9609460a640a094a064a0b39083805385b140b1a641a6b094b061b0b4a0b4909460a3b8a1b898b3a0b3908381538053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram71_run0 : Option (Grid 12) := box21995_10_gram71_run0Rows.map Grid.ofRows
private theorem box21995_10_gram71_run0_eq : (box21995_10_gram69_right.bind (run row21995Orientation.signs 32 0xa490a9609460a640a094a064a0b39083805385b140b1a641a6b094b061b0b4a0b4909460a3b8a1b898b3a0b3908381538053a8b2a0b2b351b251b05121505310)) = box21995_10_gram71_run0 := by decide +kernel

private theorem box21995_10_gram71_run : box21995_10_gram69_right.bind (run row21995Orientation.signs 32 0xa490a9609460a640a094a064a0b39083805385b140b1a641a6b094b061b0b4a0b4909460a3b8a1b898b3a0b3908381538053a8b2a0b2b351b251b05121505310) = box21995_10_gram71_run0 :=
  box21995_10_gram71_run0_eq

def box21995_10_gram71 : Tree 12 := .close 32 0xa490a9609460a640a094a064a0b39083805385b140b1a641a6b094b061b0b4a0b4909460a3b8a1b898b3a0b3908381538053a8b2a0b2b351b251b05121505310
private theorem box21995_10_gram71_checked : box21995_10_gram71.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram71_run (by decide +kernel)

def box21995_10_gram69 : Tree 12 := .split 15 0x40b1b46040b1b690b49094609083a3b898b3b310a8b280b1b351b251b051 0 5 (202479848235281) box21995_10_gram70 box21995_10_gram71
private theorem box21995_10_gram69_checked : box21995_10_gram69.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram67_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram69_run box21995_10_gram69_left_eq box21995_10_gram69_right_eq box21995_10_gram70_checked box21995_10_gram71_checked

def box21995_10_gram67 : Tree 12 := .split 10 0xa3b821538053a8b2a3b2b351b251325021505310 1 11 (75345417407991) box21995_10_gram68 box21995_10_gram69
private theorem box21995_10_gram67_checked : box21995_10_gram67.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram61_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram67_run box21995_10_gram67_left_eq box21995_10_gram67_right_eq box21995_10_gram68_checked box21995_10_gram69_checked

def box21995_10_gram61 : Tree 12 := .split 0 0x0 0 5 (197108018355788) box21995_10_gram62 box21995_10_gram67
theorem box21995_10_gram61_checked : box21995_10_gram61.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram61_run box21995_10_gram61_left_eq box21995_10_gram61_right_eq box21995_10_gram62_checked box21995_10_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
