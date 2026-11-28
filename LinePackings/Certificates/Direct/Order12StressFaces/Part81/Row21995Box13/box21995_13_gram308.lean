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
private def box21995_13_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram307_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_13_gram308_run0 : Option (Grid 12) := box21995_13_gram308_run0Rows.map Grid.ofRows
private theorem box21995_13_gram308_run0_eq : (box21995_13_gram307_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_13_gram308_run0 := by decide +kernel

private theorem box21995_13_gram308_run : box21995_13_gram307_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_13_gram308_run0 :=
  box21995_13_gram308_run0_eq

private def box21995_13_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram308_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box21995_13_gram308_left : Option (Grid 12) := box21995_13_gram308_leftRows.map Grid.ofRows
private theorem box21995_13_gram308_left_eq : splitChild? row21995Orientation.signs box21995_13_gram308_run0 0 0 0 5 (203589593897830) false = box21995_13_gram308_left := by decide +kernel

private def box21995_13_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram308_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box21995_13_gram308_right : Option (Grid 12) := box21995_13_gram308_rightRows.map Grid.ofRows
private theorem box21995_13_gram308_right_eq : splitChild? row21995Orientation.signs box21995_13_gram308_run0 0 0 0 5 (203589593897830) true = box21995_13_gram308_right := by decide +kernel

private def box21995_13_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram308_left.bind (run row21995Orientation.signs 10 0x60b27532b69090838053b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram309_run0 : Option (Grid 12) := box21995_13_gram309_run0Rows.map Grid.ofRows
private theorem box21995_13_gram309_run0_eq : (box21995_13_gram308_left.bind (run row21995Orientation.signs 10 0x60b27532b69090838053b251b051325021505310)) = box21995_13_gram309_run0 := by decide +kernel

private theorem box21995_13_gram309_run : box21995_13_gram308_left.bind (run row21995Orientation.signs 10 0x60b27532b69090838053b251b051325021505310) = box21995_13_gram309_run0 :=
  box21995_13_gram309_run0_eq

private def box21995_13_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram309_run0 0 0 1 11 (107004443824065) false).map Grid.toRows)
private def box21995_13_gram309_left : Option (Grid 12) := box21995_13_gram309_leftRows.map Grid.ofRows
private theorem box21995_13_gram309_left_eq : splitChild? row21995Orientation.signs box21995_13_gram309_run0 0 0 1 11 (107004443824065) false = box21995_13_gram309_left := by decide +kernel

private def box21995_13_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram309_run0 0 0 1 11 (107004443824065) true).map Grid.toRows)
private def box21995_13_gram309_right : Option (Grid 12) := box21995_13_gram309_rightRows.map Grid.ofRows
private theorem box21995_13_gram309_right_eq : splitChild? row21995Orientation.signs box21995_13_gram309_run0 0 0 1 11 (107004443824065) true = box21995_13_gram309_right := by decide +kernel

private def box21995_13_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram309_left.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46040b1b4a040b1b4a0b46040b1b4a0b460a0b340b1b690b460a3b880b3849360b240b1435143b0b690b460b310a8b2a0b260b254b140b1b251b051b4609460))).map Grid.toRows)
private def box21995_13_gram310_run0 : Option (Grid 12) := box21995_13_gram310_run0Rows.map Grid.ofRows
private theorem box21995_13_gram310_run0_eq : (box21995_13_gram309_left.bind (run row21995Orientation.signs 32 0x40b1b4a0b46040b1b4a0b46040b1b4a040b1b4a0b46040b1b4a0b460a0b340b1b690b460a3b880b3849360b240b1435143b0b690b460b310a8b2a0b260b254b140b1b251b051b4609460)) = box21995_13_gram310_run0 := by decide +kernel

private def box21995_13_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram310_run0.bind (run row21995Orientation.signs 5 0x40b1b4a0b46040b1b4a0))).map Grid.toRows)
private def box21995_13_gram310_run32 : Option (Grid 12) := box21995_13_gram310_run32Rows.map Grid.ofRows
private theorem box21995_13_gram310_run32_eq : (box21995_13_gram310_run0.bind (run row21995Orientation.signs 5 0x40b1b4a0b46040b1b4a0)) = box21995_13_gram310_run32 := by decide +kernel

private theorem box21995_13_gram310_run : box21995_13_gram309_left.bind (run row21995Orientation.signs 37 0x40b1b4a0b46040b1b4a0b46040b1b4a040b1b4a0b46040b1b4a0b460a0b340b1b690b460a3b880b3849360b240b1435143b0b690b460b310a8b2a0b260b254b140b1b251b051b4609460) = box21995_13_gram310_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0x40b1b4a0b46040b1b4a0b46040b1b4a040b1b4a0b46040b1b4a0b460a0b340b1b690b460a3b880b3849360b240b1435143b0b690b460b310a8b2a0b260b254b140b1b251b051b4609460 box21995_13_gram310_run0_eq (box21995_13_gram310_run32_eq)

private def box21995_13_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram310_run32 0 0 0 5 (200904397928958) false).map Grid.toRows)
private def box21995_13_gram310_left : Option (Grid 12) := box21995_13_gram310_leftRows.map Grid.ofRows
private theorem box21995_13_gram310_left_eq : splitChild? row21995Orientation.signs box21995_13_gram310_run32 0 0 0 5 (200904397928958) false = box21995_13_gram310_left := by decide +kernel

private def box21995_13_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram310_run32 0 0 0 5 (200904397928958) true).map Grid.toRows)
private def box21995_13_gram310_right : Option (Grid 12) := box21995_13_gram310_rightRows.map Grid.ofRows
private theorem box21995_13_gram310_right_eq : splitChild? row21995Orientation.signs box21995_13_gram310_run32 0 0 0 5 (200904397928958) true = box21995_13_gram310_right := by decide +kernel

private def box21995_13_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram310_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a187a194a164815361b2b7627652a842713284b142b1849191b0b4a0b690a690b4909460b7207120b31084ba85b3a2b382b3a0b3908382538153805365b260b2705275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram311_run0 : Option (Grid 12) := box21995_13_gram311_run0Rows.map Grid.ofRows
private theorem box21995_13_gram311_run0_eq : (box21995_13_gram310_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a187a194a164815361b2b7627652a842713284b142b1849191b0b4a0b690a690b4909460b7207120b31084ba85b3a2b382b3a0b3908382538153805365b260b2705275327032b351b251b051325021505310)) = box21995_13_gram311_run0 := by decide +kernel

private def box21995_13_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram311_run0.bind (run row21995Orientation.signs 14 0xa271a23171baa3b8a1b8a187a194a164815361b2b7627652a8427132))).map Grid.toRows)
private def box21995_13_gram311_run32 : Option (Grid 12) := box21995_13_gram311_run32Rows.map Grid.ofRows
private theorem box21995_13_gram311_run32_eq : (box21995_13_gram311_run0.bind (run row21995Orientation.signs 14 0xa271a23171baa3b8a1b8a187a194a164815361b2b7627652a8427132)) = box21995_13_gram311_run32 := by decide +kernel

private theorem box21995_13_gram311_run : box21995_13_gram310_left.bind (run row21995Orientation.signs 46 0xa271a23171baa3b8a1b8a187a194a164815361b2b7627652a842713284b142b1849191b0b4a0b690a690b4909460b7207120b31084ba85b3a2b382b3a0b3908382538153805365b260b2705275327032b351b251b051325021505310) = box21995_13_gram311_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xa271a23171baa3b8a1b8a187a194a164815361b2b7627652a842713284b142b1849191b0b4a0b690a690b4909460b7207120b31084ba85b3a2b382b3a0b3908382538153805365b260b2705275327032b351b251b051325021505310 box21995_13_gram311_run0_eq (box21995_13_gram311_run32_eq)

def box21995_13_gram311 : Tree 12 := .close 46 0xa271a23171baa3b8a1b8a187a194a164815361b2b7627652a842713284b142b1849191b0b4a0b690a690b4909460b7207120b31084ba85b3a2b382b3a0b3908382538153805365b260b2705275327032b351b251b051325021505310
private theorem box21995_13_gram311_checked : box21995_13_gram311.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram310_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram311_run (by decide +kernel)

private def box21995_13_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram310_right.bind (run row21995Orientation.signs 32 0xa751a531a321a52071baa3b8a1b8a187a194a094a164a064a5b3815361b2b7627652a842b73242b18491a6b091b0b4a0b690b49094607120b310321084ba738585b3a2b382b3a0b3908382538153805365b260b275327132703240b1b351b251b051b4a0b460325021505310))).map Grid.toRows)
private def box21995_13_gram312_run0 : Option (Grid 12) := box21995_13_gram312_run0Rows.map Grid.ofRows
private theorem box21995_13_gram312_run0_eq : (box21995_13_gram310_right.bind (run row21995Orientation.signs 32 0xa751a531a321a52071baa3b8a1b8a187a194a094a164a064a5b3815361b2b7627652a842b73242b18491a6b091b0b4a0b690b49094607120b310321084ba738585b3a2b382b3a0b3908382538153805365b260b275327132703240b1b351b251b051b4a0b460325021505310)) = box21995_13_gram312_run0 := by decide +kernel

private def box21995_13_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram312_run0.bind (run row21995Orientation.signs 22 0xa751a531a321a52071baa3b8a1b8a187a194a094a164a064a5b3815361b2b7627652a842b73242b18491a6b0))).map Grid.toRows)
private def box21995_13_gram312_run32 : Option (Grid 12) := box21995_13_gram312_run32Rows.map Grid.ofRows
private theorem box21995_13_gram312_run32_eq : (box21995_13_gram312_run0.bind (run row21995Orientation.signs 22 0xa751a531a321a52071baa3b8a1b8a187a194a094a164a064a5b3815361b2b7627652a842b73242b18491a6b0)) = box21995_13_gram312_run32 := by decide +kernel

private theorem box21995_13_gram312_run : box21995_13_gram310_right.bind (run row21995Orientation.signs 54 0xa751a531a321a52071baa3b8a1b8a187a194a094a164a064a5b3815361b2b7627652a842b73242b18491a6b091b0b4a0b690b49094607120b310321084ba738585b3a2b382b3a0b3908382538153805365b260b275327132703240b1b351b251b051b4a0b460325021505310) = box21995_13_gram312_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0xa751a531a321a52071baa3b8a1b8a187a194a094a164a064a5b3815361b2b7627652a842b73242b18491a6b091b0b4a0b690b49094607120b310321084ba738585b3a2b382b3a0b3908382538153805365b260b275327132703240b1b351b251b051b4a0b460325021505310 box21995_13_gram312_run0_eq (box21995_13_gram312_run32_eq)

def box21995_13_gram312 : Tree 12 := .close 54 0xa751a531a321a52071baa3b8a1b8a187a194a094a164a064a5b3815361b2b7627652a842b73242b18491a6b091b0b4a0b690b49094607120b310321084ba738585b3a2b382b3a0b3908382538153805365b260b275327132703240b1b351b251b051b4a0b460325021505310
private theorem box21995_13_gram312_checked : box21995_13_gram312.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram310_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram312_run (by decide +kernel)

def box21995_13_gram310 : Tree 12 := .split 37 0x40b1b4a0b46040b1b4a0b46040b1b4a040b1b4a0b46040b1b4a0b460a0b340b1b690b460a3b880b3849360b240b1435143b0b690b460b310a8b2a0b260b254b140b1b251b051b4609460 0 5 (200904397928958) box21995_13_gram311 box21995_13_gram312
private theorem box21995_13_gram310_checked : box21995_13_gram310.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram309_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram310_run box21995_13_gram310_left_eq box21995_13_gram310_right_eq box21995_13_gram311_checked box21995_13_gram312_checked

private def box21995_13_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram309_right.bind (run row21995Orientation.signs 26 0x40b1b46040b1b46040b1b690b460a3b8738585b3849360b240b1435143b0b690b4609460b310a8b260b254b140b1b251b051b460))).map Grid.toRows)
private def box21995_13_gram313_run0 : Option (Grid 12) := box21995_13_gram313_run0Rows.map Grid.ofRows
private theorem box21995_13_gram313_run0_eq : (box21995_13_gram309_right.bind (run row21995Orientation.signs 26 0x40b1b46040b1b46040b1b690b460a3b8738585b3849360b240b1435143b0b690b4609460b310a8b260b254b140b1b251b051b460)) = box21995_13_gram313_run0 := by decide +kernel

private theorem box21995_13_gram313_run : box21995_13_gram309_right.bind (run row21995Orientation.signs 26 0x40b1b46040b1b46040b1b690b460a3b8738585b3849360b240b1435143b0b690b4609460b310a8b260b254b140b1b251b051b460) = box21995_13_gram313_run0 :=
  box21995_13_gram313_run0_eq

private def box21995_13_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram313_run0 0 0 0 5 (200904397928958) false).map Grid.toRows)
private def box21995_13_gram313_left : Option (Grid 12) := box21995_13_gram313_leftRows.map Grid.ofRows
private theorem box21995_13_gram313_left_eq : splitChild? row21995Orientation.signs box21995_13_gram313_run0 0 0 0 5 (200904397928958) false = box21995_13_gram313_left := by decide +kernel

private def box21995_13_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram313_run0 0 0 0 5 (200904397928958) true).map Grid.toRows)
private def box21995_13_gram313_right : Option (Grid 12) := box21995_13_gram313_rightRows.map Grid.ofRows
private theorem box21995_13_gram313_right_eq : splitChild? row21995Orientation.signs box21995_13_gram313_run0 0 0 0 5 (200904397928958) true = box21995_13_gram313_right := by decide +kernel

private def box21995_13_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram313_left.bind (run row21995Orientation.signs 32 0xb7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b7627052a842b732753284b174b142b140b184917621a6b091b061b0b4a0b690b4909460b7207120b310321084baa087738585b3a2b382b380b39083825381538053a8b2a0b260b270527532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram314_run0 : Option (Grid 12) := box21995_13_gram314_run0Rows.map Grid.ofRows
private theorem box21995_13_gram314_run0_eq : (box21995_13_gram313_left.bind (run row21995Orientation.signs 32 0xb7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b7627052a842b732753284b174b142b140b184917621a6b091b061b0b4a0b690b4909460b7207120b310321084baa087738585b3a2b382b380b39083825381538053a8b2a0b260b270527532703240b1b351b251b051b460325021505310)) = box21995_13_gram314_run0 := by decide +kernel

private def box21995_13_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram314_run0.bind (run row21995Orientation.signs 30 0xb7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b7627052a842b732753284b174b142b140b184917621a6b091b061b0b4a0))).map Grid.toRows)
private def box21995_13_gram314_run32 : Option (Grid 12) := box21995_13_gram314_run32Rows.map Grid.ofRows
private theorem box21995_13_gram314_run32_eq : (box21995_13_gram314_run0.bind (run row21995Orientation.signs 30 0xb7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b7627052a842b732753284b174b142b140b184917621a6b091b061b0b4a0)) = box21995_13_gram314_run32 := by decide +kernel

private theorem box21995_13_gram314_run : box21995_13_gram313_left.bind (run row21995Orientation.signs 62 0xb7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b7627052a842b732753284b174b142b140b184917621a6b091b061b0b4a0b690b4909460b7207120b310321084baa087738585b3a2b382b380b39083825381538053a8b2a0b260b270527532703240b1b351b251b051b460325021505310) = box21995_13_gram314_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0xb7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b7627052a842b732753284b174b142b140b184917621a6b091b061b0b4a0b690b4909460b7207120b310321084baa087738585b3a2b382b380b39083825381538053a8b2a0b260b270527532703240b1b351b251b051b460325021505310 box21995_13_gram314_run0_eq (box21995_13_gram314_run32_eq)

def box21995_13_gram314 : Tree 12 := .close 62 0xb7a1b741a1b0b4a0b46074ba71baa187a087a194a094a164a06480b360b2b7627052a842b732753284b174b142b140b184917621a6b091b061b0b4a0b690b4909460b7207120b310321084baa087738585b3a2b382b380b39083825381538053a8b2a0b260b270527532703240b1b351b251b051b460325021505310
private theorem box21995_13_gram314_checked : box21995_13_gram314.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram313_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram314_run (by decide +kernel)

private def box21995_13_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram313_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a187a194a164b7627652a842b73284b142b18491a6b091b061b0b4a0b49094607120b310321084ba738585b3a2b382b3a0b39083825381538053a8b265b2a0b260b27132703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram315_run0 : Option (Grid 12) := box21995_13_gram315_run0Rows.map Grid.ofRows
private theorem box21995_13_gram315_run0_eq : (box21995_13_gram313_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a187a194a164b7627652a842b73284b142b18491a6b091b061b0b4a0b49094607120b310321084ba738585b3a2b382b3a0b39083825381538053a8b265b2a0b260b27132703240b1b351b251b051b460325021505310)) = box21995_13_gram315_run0 := by decide +kernel

private def box21995_13_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram315_run0.bind (run row21995Orientation.signs 15 0xa271a23171baa3b8a187a194a164b7627652a842b73284b142b18491a6b0))).map Grid.toRows)
private def box21995_13_gram315_run32 : Option (Grid 12) := box21995_13_gram315_run32Rows.map Grid.ofRows
private theorem box21995_13_gram315_run32_eq : (box21995_13_gram315_run0.bind (run row21995Orientation.signs 15 0xa271a23171baa3b8a187a194a164b7627652a842b73284b142b18491a6b0)) = box21995_13_gram315_run32 := by decide +kernel

private theorem box21995_13_gram315_run : box21995_13_gram313_right.bind (run row21995Orientation.signs 47 0xa271a23171baa3b8a187a194a164b7627652a842b73284b142b18491a6b091b061b0b4a0b49094607120b310321084ba738585b3a2b382b3a0b39083825381538053a8b265b2a0b260b27132703240b1b351b251b051b460325021505310) = box21995_13_gram315_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xa271a23171baa3b8a187a194a164b7627652a842b73284b142b18491a6b091b061b0b4a0b49094607120b310321084ba738585b3a2b382b3a0b39083825381538053a8b265b2a0b260b27132703240b1b351b251b051b460325021505310 box21995_13_gram315_run0_eq (box21995_13_gram315_run32_eq)

def box21995_13_gram315 : Tree 12 := .close 47 0xa271a23171baa3b8a187a194a164b7627652a842b73284b142b18491a6b091b061b0b4a0b49094607120b310321084ba738585b3a2b382b3a0b39083825381538053a8b265b2a0b260b27132703240b1b351b251b051b460325021505310
private theorem box21995_13_gram315_checked : box21995_13_gram315.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram313_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram315_run (by decide +kernel)

def box21995_13_gram313 : Tree 12 := .split 26 0x40b1b46040b1b46040b1b690b460a3b8738585b3849360b240b1435143b0b690b4609460b310a8b260b254b140b1b251b051b460 0 5 (200904397928958) box21995_13_gram314 box21995_13_gram315
private theorem box21995_13_gram313_checked : box21995_13_gram313.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram309_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram313_run box21995_13_gram313_left_eq box21995_13_gram313_right_eq box21995_13_gram314_checked box21995_13_gram315_checked

def box21995_13_gram309 : Tree 12 := .split 10 0x60b27532b69090838053b251b051325021505310 1 11 (107004443824065) box21995_13_gram310 box21995_13_gram313
private theorem box21995_13_gram309_checked : box21995_13_gram309.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram308_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram309_run box21995_13_gram309_left_eq box21995_13_gram309_right_eq box21995_13_gram310_checked box21995_13_gram313_checked

private def box21995_13_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram308_right.bind (run row21995Orientation.signs 28 0x8493435154b140b143b0b490b46040b1b690b49094609083825360b2b6907120a3b880b390838053a8b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram316_run0 : Option (Grid 12) := box21995_13_gram316_run0Rows.map Grid.ofRows
private theorem box21995_13_gram316_run0_eq : (box21995_13_gram308_right.bind (run row21995Orientation.signs 28 0x8493435154b140b143b0b490b46040b1b690b49094609083825360b2b6907120a3b880b390838053a8b27032b351b251b051325021505310)) = box21995_13_gram316_run0 := by decide +kernel

private theorem box21995_13_gram316_run : box21995_13_gram308_right.bind (run row21995Orientation.signs 28 0x8493435154b140b143b0b490b46040b1b690b49094609083825360b2b6907120a3b880b390838053a8b27032b351b251b051325021505310) = box21995_13_gram316_run0 :=
  box21995_13_gram316_run0_eq

private def box21995_13_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram316_run0 0 0 1 11 (107004443824065) false).map Grid.toRows)
private def box21995_13_gram316_left : Option (Grid 12) := box21995_13_gram316_leftRows.map Grid.ofRows
private theorem box21995_13_gram316_left_eq : splitChild? row21995Orientation.signs box21995_13_gram316_run0 0 0 1 11 (107004443824065) false = box21995_13_gram316_left := by decide +kernel

private def box21995_13_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram316_run0 0 0 1 11 (107004443824065) true).map Grid.toRows)
private def box21995_13_gram316_right : Option (Grid 12) := box21995_13_gram316_rightRows.map Grid.ofRows
private theorem box21995_13_gram316_right_eq : splitChild? row21995Orientation.signs box21995_13_gram316_run0 0 0 1 11 (107004443824065) true = box21995_13_gram316_right := by decide +kernel

private def box21995_13_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram316_left.bind (run row21995Orientation.signs 32 0x60a4a69460a2a072a271a23194a09460a940a64071baa1b8a194a094a0b3b7a3a2b140b1b781b481a9b0a3b094a0a690b490946084baa3b87385a1b4a094a8548153a5b185b184b154b1a0b140b1b4a0b4909460a1b440b1a1b091b0b4a0b490946084baa0b39083815360b285b140b18491b4a0b690b460a3b8a1b598b3a5b3a0b3b2538153a8b2a0b260b285b140b1b351b251b05191b0b490b4609460))).map Grid.toRows)
private def box21995_13_gram317_run0 : Option (Grid 12) := box21995_13_gram317_run0Rows.map Grid.ofRows
private theorem box21995_13_gram317_run0_eq : (box21995_13_gram316_left.bind (run row21995Orientation.signs 32 0x60a4a69460a2a072a271a23194a09460a940a64071baa1b8a194a094a0b3b7a3a2b140b1b781b481a9b0a3b094a0a690b490946084baa3b87385a1b4a094a8548153a5b185b184b154b1a0b140b1b4a0b4909460a1b440b1a1b091b0b4a0b490946084baa0b39083815360b285b140b18491b4a0b690b460a3b8a1b598b3a5b3a0b3b2538153a8b2a0b260b285b140b1b351b251b05191b0b490b4609460)) = box21995_13_gram317_run0 := by decide +kernel

private def box21995_13_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram317_run0.bind (run row21995Orientation.signs 32 0x60a4a69460a2a072a271a23194a09460a940a64071baa1b8a194a094a0b3b7a3a2b140b1b781b481a9b0a3b094a0a690b490946084baa3b87385a1b4a094a8548153a5b185b184b154b1a0b140b1b4a0b4909460a1b440b1a1b091b0b4a0))).map Grid.toRows)
private def box21995_13_gram317_run32 : Option (Grid 12) := box21995_13_gram317_run32Rows.map Grid.ofRows
private theorem box21995_13_gram317_run32_eq : (box21995_13_gram317_run0.bind (run row21995Orientation.signs 32 0x60a4a69460a2a072a271a23194a09460a940a64071baa1b8a194a094a0b3b7a3a2b140b1b781b481a9b0a3b094a0a690b490946084baa3b87385a1b4a094a8548153a5b185b184b154b1a0b140b1b4a0b4909460a1b440b1a1b091b0b4a0)) = box21995_13_gram317_run32 := by decide +kernel

private def box21995_13_gram317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram317_run32.bind (run row21995Orientation.signs 15 0x60a4a69460a2a072a271a23194a09460a940a64071baa1b8a194a094a0b3))).map Grid.toRows)
private def box21995_13_gram317_run64 : Option (Grid 12) := box21995_13_gram317_run64Rows.map Grid.ofRows
private theorem box21995_13_gram317_run64_eq : (box21995_13_gram317_run32.bind (run row21995Orientation.signs 15 0x60a4a69460a2a072a271a23194a09460a940a64071baa1b8a194a094a0b3)) = box21995_13_gram317_run64 := by decide +kernel

private theorem box21995_13_gram317_run : box21995_13_gram316_left.bind (run row21995Orientation.signs 79 0x60a4a69460a2a072a271a23194a09460a940a64071baa1b8a194a094a0b3b7a3a2b140b1b781b481a9b0a3b094a0a690b490946084baa3b87385a1b4a094a8548153a5b185b184b154b1a0b140b1b4a0b4909460a1b440b1a1b091b0b4a0b490946084baa0b39083815360b285b140b18491b4a0b690b460a3b8a1b598b3a5b3a0b3b2538153a8b2a0b260b285b140b1b351b251b05191b0b490b4609460) = box21995_13_gram317_run64 :=
  run_from_eq row21995Orientation.signs 32 47 0x60a4a69460a2a072a271a23194a09460a940a64071baa1b8a194a094a0b3b7a3a2b140b1b781b481a9b0a3b094a0a690b490946084baa3b87385a1b4a094a8548153a5b185b184b154b1a0b140b1b4a0b4909460a1b440b1a1b091b0b4a0b490946084baa0b39083815360b285b140b18491b4a0b690b460a3b8a1b598b3a5b3a0b3b2538153a8b2a0b260b285b140b1b351b251b05191b0b490b4609460 box21995_13_gram317_run0_eq (run_from_eq row21995Orientation.signs 32 15 0x60a4a69460a2a072a271a23194a09460a940a64071baa1b8a194a094a0b3b7a3a2b140b1b781b481a9b0a3b094a0a690b490946084baa3b87385a1b4a094a8548153a5b185b184b154b1a0b140b1b4a0b4909460a1b440b1a1b091b0b4a0 box21995_13_gram317_run32_eq (box21995_13_gram317_run64_eq))

def box21995_13_gram317 : Tree 12 := .close 79 0x60a4a69460a2a072a271a23194a09460a940a64071baa1b8a194a094a0b3b7a3a2b140b1b781b481a9b0a3b094a0a690b490946084baa3b87385a1b4a094a8548153a5b185b184b154b1a0b140b1b4a0b4909460a1b440b1a1b091b0b4a0b490946084baa0b39083815360b285b140b18491b4a0b690b460a3b8a1b598b3a5b3a0b3b2538153a8b2a0b260b285b140b1b351b251b05191b0b490b4609460
private theorem box21995_13_gram317_checked : box21995_13_gram317.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram316_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram317_run (by decide +kernel)

private def box21995_13_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram316_right.bind (run row21995Orientation.signs 32 0xa087a875a09470a2a072a5b1a0b170b140b1b7a1b481a271a231a9b094a0b490946084ba71baa3b8a1b8a194a094a854a0b3a5b154b1a0b140b1b781b4a0b4909460a3b8a1b4a84284b142b140b1b4a0b46084ba815340b18491b4a0b690b4609460a2b3a0b360b240b191b0b4a0b690b4909460b720a3b8a1b5a5b385b3a0b3b253a8b2a0b260b240b1b351b251b051b490b460))).map Grid.toRows)
private def box21995_13_gram318_run0 : Option (Grid 12) := box21995_13_gram318_run0Rows.map Grid.ofRows
private theorem box21995_13_gram318_run0_eq : (box21995_13_gram316_right.bind (run row21995Orientation.signs 32 0xa087a875a09470a2a072a5b1a0b170b140b1b7a1b481a271a231a9b094a0b490946084ba71baa3b8a1b8a194a094a854a0b3a5b154b1a0b140b1b781b4a0b4909460a3b8a1b4a84284b142b140b1b4a0b46084ba815340b18491b4a0b690b4609460a2b3a0b360b240b191b0b4a0b690b4909460b720a3b8a1b5a5b385b3a0b3b253a8b2a0b260b240b1b351b251b051b490b460)) = box21995_13_gram318_run0 := by decide +kernel

private def box21995_13_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram318_run0.bind (run row21995Orientation.signs 32 0xa087a875a09470a2a072a5b1a0b170b140b1b7a1b481a271a231a9b094a0b490946084ba71baa3b8a1b8a194a094a854a0b3a5b154b1a0b140b1b781b4a0b4909460a3b8a1b4a84284b142b140b1b4a0b46084ba))).map Grid.toRows)
private def box21995_13_gram318_run32 : Option (Grid 12) := box21995_13_gram318_run32Rows.map Grid.ofRows
private theorem box21995_13_gram318_run32_eq : (box21995_13_gram318_run0.bind (run row21995Orientation.signs 32 0xa087a875a09470a2a072a5b1a0b170b140b1b7a1b481a271a231a9b094a0b490946084ba71baa3b8a1b8a194a094a854a0b3a5b154b1a0b140b1b781b4a0b4909460a3b8a1b4a84284b142b140b1b4a0b46084ba)) = box21995_13_gram318_run32 := by decide +kernel

private def box21995_13_gram318_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram318_run32.bind (run row21995Orientation.signs 10 0xa087a875a09470a2a072a5b1a0b170b140b1b7a1))).map Grid.toRows)
private def box21995_13_gram318_run64 : Option (Grid 12) := box21995_13_gram318_run64Rows.map Grid.ofRows
private theorem box21995_13_gram318_run64_eq : (box21995_13_gram318_run32.bind (run row21995Orientation.signs 10 0xa087a875a09470a2a072a5b1a0b170b140b1b7a1)) = box21995_13_gram318_run64 := by decide +kernel

private theorem box21995_13_gram318_run : box21995_13_gram316_right.bind (run row21995Orientation.signs 74 0xa087a875a09470a2a072a5b1a0b170b140b1b7a1b481a271a231a9b094a0b490946084ba71baa3b8a1b8a194a094a854a0b3a5b154b1a0b140b1b781b4a0b4909460a3b8a1b4a84284b142b140b1b4a0b46084ba815340b18491b4a0b690b4609460a2b3a0b360b240b191b0b4a0b690b4909460b720a3b8a1b5a5b385b3a0b3b253a8b2a0b260b240b1b351b251b051b490b460) = box21995_13_gram318_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0xa087a875a09470a2a072a5b1a0b170b140b1b7a1b481a271a231a9b094a0b490946084ba71baa3b8a1b8a194a094a854a0b3a5b154b1a0b140b1b781b4a0b4909460a3b8a1b4a84284b142b140b1b4a0b46084ba815340b18491b4a0b690b4609460a2b3a0b360b240b191b0b4a0b690b4909460b720a3b8a1b5a5b385b3a0b3b253a8b2a0b260b240b1b351b251b051b490b460 box21995_13_gram318_run0_eq (run_from_eq row21995Orientation.signs 32 10 0xa087a875a09470a2a072a5b1a0b170b140b1b7a1b481a271a231a9b094a0b490946084ba71baa3b8a1b8a194a094a854a0b3a5b154b1a0b140b1b781b4a0b4909460a3b8a1b4a84284b142b140b1b4a0b46084ba box21995_13_gram318_run32_eq (box21995_13_gram318_run64_eq))

def box21995_13_gram318 : Tree 12 := .close 74 0xa087a875a09470a2a072a5b1a0b170b140b1b7a1b481a271a231a9b094a0b490946084ba71baa3b8a1b8a194a094a854a0b3a5b154b1a0b140b1b781b4a0b4909460a3b8a1b4a84284b142b140b1b4a0b46084ba815340b18491b4a0b690b4609460a2b3a0b360b240b191b0b4a0b690b4909460b720a3b8a1b5a5b385b3a0b3b253a8b2a0b260b240b1b351b251b051b490b460
private theorem box21995_13_gram318_checked : box21995_13_gram318.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram316_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram318_run (by decide +kernel)

def box21995_13_gram316 : Tree 12 := .split 28 0x8493435154b140b143b0b490b46040b1b690b49094609083825360b2b6907120a3b880b390838053a8b27032b351b251b051325021505310 1 11 (107004443824065) box21995_13_gram317 box21995_13_gram318
private theorem box21995_13_gram316_checked : box21995_13_gram316.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram308_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram316_run box21995_13_gram316_left_eq box21995_13_gram316_right_eq box21995_13_gram317_checked box21995_13_gram318_checked

def box21995_13_gram308 : Tree 12 := .split 2 0x98b3b351 0 5 (203589593897830) box21995_13_gram309 box21995_13_gram316
theorem box21995_13_gram308_checked : box21995_13_gram308.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram307_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram308_run box21995_13_gram308_left_eq box21995_13_gram308_right_eq box21995_13_gram309_checked box21995_13_gram316_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
